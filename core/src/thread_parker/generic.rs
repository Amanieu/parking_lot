//! A thread parker built on `std::thread::park`, for platforms without a
//! parking facility of their own. std's `park` is the platform's best way to
//! wait - a futex or an OS event where there is one - so a parked thread
//! sleeps instead of spinning.

use core::cell::UnsafeCell;
use core::sync::atomic::{AtomicBool, Ordering};
use std::thread::{self, Thread};
use std::time::Instant;

// Helper type for putting a thread to sleep until some other thread wakes it up
pub struct ThreadParker {
    parked: AtomicBool,
    // The parked thread, set by `prepare_park` and read by `unpark_lock`,
    // which the queue lock orders after it.
    thread: UnsafeCell<Option<Thread>>,
}

impl super::ThreadParkerT for ThreadParker {
    type UnparkHandle = UnparkHandle;

    const IS_CHEAP_TO_CONSTRUCT: bool = true;

    #[inline]
    fn new() -> ThreadParker {
        ThreadParker {
            parked: AtomicBool::new(false),
            thread: UnsafeCell::new(None),
        }
    }

    #[inline]
    unsafe fn prepare_park(&self) {
        // SAFETY: the local thread owns the parker until it is queued.
        let thread = unsafe { &mut *self.thread.get() };
        if thread.is_none() {
            *thread = Some(thread::current());
        }
        self.parked.store(true, Ordering::Relaxed);
    }

    #[inline]
    unsafe fn timed_out(&self) -> bool {
        self.parked.load(Ordering::Relaxed)
    }

    #[inline]
    unsafe fn park(&self) {
        // `park` may return spuriously: the flag says when it is over.
        while self.parked.load(Ordering::Acquire) {
            thread::park();
        }
    }

    #[inline]
    unsafe fn park_until(&self, timeout: Instant) -> bool {
        while self.parked.load(Ordering::Acquire) {
            let now = Instant::now();
            if now >= timeout {
                return false;
            }
            thread::park_timeout(timeout - now);
        }
        true
    }

    #[inline]
    unsafe fn unpark_lock(&self) -> UnparkHandle {
        // The handle is taken before the flag is cleared: once it is, the
        // parked thread may return and drop the parker. A `Thread` stays
        // valid after its thread is gone, so a late unpark is harmless.
        //
        // SAFETY: the caller owns the parked thread's data, and
        // `prepare_park` set the thread before the data was queued.
        let thread = unsafe { (*self.thread.get()).clone() };
        self.parked.store(false, Ordering::Release);
        UnparkHandle(thread)
    }
}

pub struct UnparkHandle(Option<Thread>);

impl super::UnparkHandleT for UnparkHandle {
    #[inline]
    unsafe fn unpark(self) {
        if let Some(thread) = self.0 {
            thread.unpark();
        }
    }
}

#[inline]
pub fn thread_yield() {
    thread::yield_now();
}
