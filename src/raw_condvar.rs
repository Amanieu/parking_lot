use crate::raw_mutex::{RawMutex, TOKEN_HANDOFF, TOKEN_NORMAL};
use crate::{deadlock, util};
use core::{
    cell::Cell,
    ptr,
    sync::atomic::{AtomicPtr, Ordering},
};
use lock_api::RawMutex as RawMutex_;
use parking_lot_core::{self, DEFAULT_PARK_TOKEN, ParkResult, RequeueOp, UnparkResult};
use std::time::{Duration, Instant};

/// A raw condition variable.
///
/// Waits never return spuriously. [`notify_one`](lock_api::RawCondvar::notify_one)
/// returns exactly whether a waiting thread was selected for notification, and
/// [`notify_all`](lock_api::RawCondvar::notify_all) returns the exact number of
/// waiting threads selected. A thread requeued directly onto the associated
/// mutex is considered notified.
pub struct RawCondvar {
    state: AtomicPtr<RawMutex>,
}

// SAFETY: Waiting atomically releases and re-acquires the mutex, does not wake
// spuriously, and safely panics if used with distinct mutexes simultaneously.
unsafe impl lock_api::RawCondvar for RawCondvar {
    const INIT: Self = RawCondvar {
        state: AtomicPtr::new(ptr::null_mut()),
    };

    type RawMutex = RawMutex;

    unsafe fn wait(&self, mutex: &RawMutex, _guard: &mut crate::GuardMarker) {
        self.wait_until_internal(mutex, None);
    }

    #[inline]
    fn notify_one(&self) -> bool {
        // Nothing to do if there are no waiting threads
        let state = self.state.load(Ordering::Relaxed);
        if state.is_null() {
            return false;
        }

        self.notify_one_slow(state)
    }

    #[inline]
    fn notify_all(&self) -> usize {
        // Nothing to do if there are no waiting threads
        let state = self.state.load(Ordering::Relaxed);
        if state.is_null() {
            return 0;
        }

        self.notify_all_slow(state)
    }
}

// SAFETY: The timed waits uphold the same requirements as the untimed wait and
// accurately distinguish notification from timeout.
unsafe impl lock_api::RawCondvarTimed for RawCondvar {
    fn checked_duration_to_instant(timeout: &Duration) -> Option<Instant> {
        util::to_deadline(*timeout)
    }

    unsafe fn wait_for(
        &self,
        mutex: &RawMutex,
        _guard: &mut crate::GuardMarker,
        timeout: &Duration,
    ) -> bool {
        let deadline = util::to_deadline(*timeout);
        self.wait_until_internal(mutex, deadline)
    }

    unsafe fn wait_until(
        &self,
        mutex: &RawMutex,
        _guard: &mut crate::GuardMarker,
        timeout: &Instant,
    ) -> bool {
        self.wait_until_internal(mutex, Some(*timeout))
    }
}

impl RawCondvar {
    #[cold]
    fn notify_one_slow(&self, mutex: *mut RawMutex) -> bool {
        // Unpark one thread or requeue it onto the mutex
        let from = ptr::from_ref(self).addr();
        let to = mutex.addr();
        let validate = || {
            // Make sure that our atomic state still points to the same
            // mutex. If not then it means that all threads on the current
            // mutex were woken up and a new waiting thread switched to a
            // different mutex. In that case we can get away with doing
            // nothing.
            let current_mutex = self.state.load(Ordering::Relaxed);
            if current_mutex != mutex {
                return RequeueOp::Abort;
            }

            // The address may have been reused for a new mutex. Use the
            // pointer loaded under the queue locks to preserve its provenance.

            // Unpark one thread if the mutex is unlocked, otherwise
            // requeue it onto the mutex. This is safe to do here
            // since unlocking the mutex when the parked bit is set requires
            // locking the queue. There is the possibility of a race if the
            // mutex gets locked after we check, but that doesn't matter in
            // this case.
            if unsafe { (*current_mutex).mark_parked_if_locked() } {
                RequeueOp::RequeueOne
            } else {
                RequeueOp::UnparkOne
            }
        };
        let callback = |_op, result: UnparkResult| {
            // Clear our state if there are no more waiting threads
            if !result.have_more_threads {
                self.state.store(ptr::null_mut(), Ordering::Relaxed);
            }
            TOKEN_NORMAL
        };
        let res = unsafe { parking_lot_core::unpark_requeue(from, to, validate, callback) };

        res.unparked_threads + res.requeued_threads != 0
    }

    #[cold]
    fn notify_all_slow(&self, mutex: *mut RawMutex) -> usize {
        // Unpark one thread and requeue the rest onto the mutex
        let from = ptr::from_ref(self).addr();
        let to = mutex.addr();
        let current_mutex = Cell::new(mutex);
        let validate = || {
            // Make sure that our atomic state still points to the same
            // mutex. If not then it means that all threads on the current
            // mutex were woken up and a new waiting thread switched to a
            // different mutex. In that case we can get away with doing
            // nothing.
            let state = self.state.load(Ordering::Relaxed);
            if state != mutex {
                return RequeueOp::Abort;
            }

            // Keep the pointer loaded under the queue locks for the callback
            // too: the earlier snapshot may have stale provenance even when
            // its address matches, and we clear our state below.
            current_mutex.set(state);

            // Clear our state since we are going to unpark or requeue all
            // threads.
            self.state.store(ptr::null_mut(), Ordering::Relaxed);

            // Unpark one thread if the mutex is unlocked, otherwise just
            // requeue everything to the mutex. This is safe to do here
            // since unlocking the mutex when the parked bit is set requires
            // locking the queue. There is the possibility of a race if the
            // mutex gets locked after we check, but that doesn't matter in
            // this case.
            if unsafe { (*state).mark_parked_if_locked() } {
                RequeueOp::RequeueAll
            } else {
                RequeueOp::UnparkOneRequeueRest
            }
        };
        let callback = |op, result: UnparkResult| {
            // If we requeued threads to the mutex, mark it as having
            // parked threads. The RequeueAll case is already handled above.
            if op == RequeueOp::UnparkOneRequeueRest && result.requeued_threads != 0 {
                unsafe { (*current_mutex.get()).mark_parked() };
            }
            TOKEN_NORMAL
        };
        let res = unsafe { parking_lot_core::unpark_requeue(from, to, validate, callback) };

        res.unparked_threads + res.requeued_threads
    }

    // This is a non-generic function to reduce the monomorphization cost of
    // using `wait_until`.
    fn wait_until_internal(&self, mutex: &RawMutex, timeout: Option<Instant>) -> bool {
        let result;
        let mut requeued = false;

        // Stop recording ownership before ThreadData is transferred to the
        // parking lot. The physical unlock remains in `before_sleep` so that
        // unlocking and parking are atomic with respect to notification.
        let mutex_addr = ptr::from_ref(mutex).addr();
        unsafe { deadlock::release_resource(mutex_addr) };

        {
            let addr = ptr::from_ref(self).addr();
            let lock_addr = mutex as *const _ as *mut _;
            let validate = || {
                // Ensure we don't use two different mutexes with the same
                // Condvar at the same time. This is done while locked to
                // avoid races with notify_one
                let state = self.state.load(Ordering::Relaxed);
                if state.is_null() {
                    self.state.store(lock_addr, Ordering::Relaxed);
                } else if state != lock_addr {
                    return false;
                }
                true
            };
            let before_sleep = || {
                // Unlock the mutex before sleeping...
                unsafe { mutex.unlock_inner() };
            };
            let timed_out = |k, was_last_thread| {
                // If we were requeued to a mutex, then we did not time out.
                // We'll just park ourselves on the mutex again when we try
                // to lock it later.
                requeued = k != addr;

                // If we were the last thread on the queue then we need to
                // clear our state. This is normally done by the
                // notify_{one,all} functions when not timing out.
                if !requeued && was_last_thread {
                    self.state.store(ptr::null_mut(), Ordering::Relaxed);
                }
            };
            result = unsafe {
                parking_lot_core::park(
                    addr,
                    validate,
                    before_sleep,
                    timed_out,
                    DEFAULT_PARK_TOKEN,
                    timeout,
                )
            };
        }

        // Panic if we tried to use multiple mutexes with a Condvar. Note
        // that at this point the MutexGuard is still locked. It will be
        // unlocked by the unwinding logic.
        if result == ParkResult::Invalid {
            // We never got around to unlocking the mutex.
            unsafe { deadlock::acquire_resource(mutex_addr) };
            panic!("attempted to use a condition variable with more than one mutex");
        }

        // ... and re-lock it once we are done sleeping
        if result == ParkResult::Unparked(TOKEN_HANDOFF) {
            unsafe { deadlock::acquire_resource(mutex_addr) };
        } else {
            mutex.lock();
        }

        !(result.is_unparked() || requeued)
    }
}

#[cfg(test)]
mod tests {
    use crate::{Condvar, Mutex};
    use core::sync::atomic::Ordering;
    use std::{sync::mpsc, thread};

    // A notifier may be descheduled after its fast-path snapshot and resume
    // after the condvar has switched to a new mutex at the same address.
    fn notify_after_mutex_replacement(notify_all: bool) {
        let cv = Condvar::new();
        let mut mutex = Box::new(Mutex::new(()));
        let snapshot = thread::scope(|scope| {
            let waiter = scope.spawn(|| {
                let mut guard = mutex.lock();
                cv.wait(&mut guard);
            });
            let snapshot = loop {
                let pointer = cv.raw().state.load(Ordering::Relaxed);
                if !pointer.is_null() {
                    break pointer;
                }
                thread::yield_now();
            };
            assert_eq!(cv.notify_all(), 1);
            waiter.join().unwrap();
            snapshot
        });
        assert!(cv.raw().state.load(Ordering::Relaxed).is_null());

        // All old waits and borrows have ended. Safe exclusive replacement
        // invalidates the snapshot's provenance without depending on allocator
        // reuse. This is detected by Miri even though the address is unchanged.
        *mutex = Mutex::new(());
        thread::scope(|scope| {
            let mut waiters = Vec::new();
            for _ in 0..2 {
                let (ready_tx, ready_rx) = mpsc::sync_channel(0);
                let mutex = &*mutex;
                let cv = &cv;
                waiters.push(scope.spawn(move || {
                    let mut guard = mutex.lock();
                    ready_tx.send(()).unwrap();
                    cv.wait(&mut guard);
                }));
                ready_rx.recv().unwrap();
                // Acquiring the mutex proves this waiter has enqueued itself
                // and released the mutex before the notification below.
                drop(mutex.lock());
            }
            assert_eq!(
                cv.raw().state.load(Ordering::Relaxed).addr(),
                snapshot.addr()
            );
            if notify_all {
                // Also covers the callback which marks a mutex as parked after
                // requeuing the second waiter.
                assert_eq!(cv.raw().notify_all_slow(snapshot), 2);
            } else {
                assert!(cv.raw().notify_one_slow(snapshot));
                assert_eq!(cv.notify_all(), 1);
            }
            for waiter in waiters {
                waiter.join().unwrap();
            }
        });
    }

    #[test]
    fn notify_one_after_mutex_replacement() {
        notify_after_mutex_replacement(false);
    }

    #[test]
    fn notify_all_after_mutex_replacement() {
        notify_after_mutex_replacement(true);
    }
}
