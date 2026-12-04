use core::ptr::NonNull;

/// Runs a deferred lock operation on normal return and unwind.
pub(crate) struct OnDrop<T, F: FnOnce(T)>(Option<(T, F)>);

impl<T, F: FnOnce(T)> OnDrop<T, F> {
    #[inline]
    pub(crate) fn new(state: T, restore: F) -> Self {
        Self(Some((state, restore)))
    }

    #[cfg(feature = "atomic_usize")]
    #[inline]
    pub(crate) fn state_mut(&mut self) -> &mut T {
        // Only Drop takes the state.
        &mut self.0.as_mut().unwrap().0
    }
}

impl<T, F: FnOnce(T)> Drop for OnDrop<T, F> {
    #[inline]
    fn drop(&mut self) {
        if let Some((state, restore)) = self.0.take() {
            restore(state);
        }
    }
}

/// Runs `f`, aborting the process if it unwinds.
///
/// This is used for raw lock operations whose panic behavior would otherwise
/// leave a safe guard with unknown lock ownership.
#[inline]
pub(crate) fn abort_on_panic<T>(f: impl FnOnce() -> T) -> T {
    struct AbortOnDrop;

    impl Drop for AbortOnDrop {
        fn drop(&mut self) {
            panic!("aborting due to panic while changing lock ownership");
        }
    }

    let guard = AbortOnDrop;
    let result = f();
    core::mem::forget(guard);
    result
}

/// A raw pointer carrying shared guard access to `T`.
pub(crate) struct SharedGuardData<T: ?Sized>(NonNull<T>);

impl<T: ?Sized> SharedGuardData<T> {
    #[inline]
    pub(crate) fn new(data: &T) -> Self {
        Self(NonNull::from(data))
    }

    #[inline]
    pub(crate) unsafe fn as_ref(&self) -> &T {
        unsafe { self.0.as_ref() }
    }
}

// SAFETY: Moving this pointer between threads only permits shared access to `T`,
// which is safe when `T: Sync`.
unsafe impl<T: Sync + ?Sized> Send for SharedGuardData<T> {}
// SAFETY: Sharing this pointer between threads only permits shared access to
// `T`, which is safe when `T: Sync`.
unsafe impl<T: Sync + ?Sized> Sync for SharedGuardData<T> {}

/// A raw pointer carrying exclusive guard access to `T`.
// This deliberately uses `*mut T` instead of `NonNull<T>` to preserve the
// invariance of exclusive access over `T`.
pub(crate) struct ExclusiveGuardData<T: ?Sized>(*mut T);

impl<T: ?Sized> ExclusiveGuardData<T> {
    #[inline]
    pub(crate) fn new(data: &mut T) -> Self {
        Self(data)
    }

    #[inline]
    pub(crate) unsafe fn as_ref(&self) -> &T {
        unsafe { self.0.as_ref_unchecked() }
    }

    #[inline]
    pub(crate) unsafe fn as_mut(&mut self) -> &mut T {
        unsafe { self.0.as_mut_unchecked() }
    }
}

// SAFETY: Moving this pointer transfers exclusive access to `T`, which is safe
// when `T: Send`.
unsafe impl<T: Send + ?Sized> Send for ExclusiveGuardData<T> {}
// SAFETY: A shared reference to this pointer only permits shared access to `T`,
// which is safe when `T: Sync`.
unsafe impl<T: Sync + ?Sized> Sync for ExclusiveGuardData<T> {}
