//! The wiping of secrets that happens by itself (the feature `zeroize`).
//!
//! The drops of this crate's secret types and the scratch buffers of its operations wipe through
//! these helpers, which do nothing without the feature. Explicit calls of [`Zeroize::zeroize`]
//! and the [`zeroize::Zeroizing`] buffers that the API returns (the encodings of secrets) wipe
//! either way, so that no public type or signature depends on the feature.

use core::ops::{Deref, DerefMut};

use zeroize::Zeroize;

/// Whether secrets are wiped by themselves: on drop and after an operation (the feature
/// `zeroize`).
pub(crate) const ENABLED: bool = cfg!(feature = "zeroize");

/// [`zeroize::ZeroizeOnDrop`] with the feature `zeroize`, and every type without it: the bound
/// of the associated types that hold secrets, which wipe on drop only with the feature.
#[cfg(feature = "zeroize")]
pub trait WipedOnDrop: zeroize::ZeroizeOnDrop {}
#[cfg(feature = "zeroize")]
impl<T: zeroize::ZeroizeOnDrop + ?Sized> WipedOnDrop for T {}

/// [`zeroize::ZeroizeOnDrop`] with the feature `zeroize`, and every type without it: the bound
/// of the associated types that hold secrets, which wipe on drop only with the feature.
#[cfg(not(feature = "zeroize"))]
pub trait WipedOnDrop {}
#[cfg(not(feature = "zeroize"))]
impl<T: ?Sized> WipedOnDrop for T {}

/// A value wiped on drop by its own `Zeroize`, with the feature: [`zeroize::Zeroizing`] for the
/// temporaries of an operation. An explicit [`Zeroize::zeroize`] wipes it either way.
#[derive(Clone, Default)]
pub(crate) struct Secret<T: Zeroize>(T);

impl<T: Zeroize> Secret<T> {
    /// Wraps `value`.
    #[inline]
    pub(crate) fn new(value: T) -> Self {
        Self(value)
    }
}

impl<T: Zeroize> Deref for Secret<T> {
    type Target = T;

    #[inline]
    fn deref(&self) -> &T {
        &self.0
    }
}

impl<T: Zeroize> DerefMut for Secret<T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut T {
        &mut self.0
    }
}

impl<T: Zeroize> Zeroize for Secret<T> {
    fn zeroize(&mut self) {
        self.0.zeroize();
    }
}

impl<T: Zeroize> Drop for Secret<T> {
    #[inline]
    fn drop(&mut self) {
        if ENABLED {
            self.0.zeroize();
        }
    }
}

impl<T: Zeroize> core::fmt::Debug for Secret<T> {
    /// Nothing of the value.
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("Secret(..)")
    }
}
