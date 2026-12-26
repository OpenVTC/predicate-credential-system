//! The caller's random number generator for quadric-uov and voleith, which take the `CryptoRng` of
//! `rand_core` 0.10, while the algorithms of this crate take the `RngCore + CryptoRng` of
//! `rand_core` 0.6 (those of rand 0.8), as the curve library and arkworks do.

use core::convert::Infallible;

use rand_core::{CryptoRng, RngCore};
use voleith::rand_core::{TryCryptoRng, TryRng};

/// A generator of `rand_core` 0.6 as one of `rand_core` 0.10. Every request goes to the generator
/// as it is, so the two crates draw the bytes that the generator would have given them. A generator
/// that fails panics, as with `rand_core` 0.6.
pub(crate) struct Bridge<'a, R: ?Sized>(pub(crate) &'a mut R);

impl<R: RngCore + ?Sized> TryRng for Bridge<'_, R> {
    type Error = Infallible;

    fn try_next_u32(&mut self) -> Result<u32, Infallible> {
        Ok(self.0.next_u32())
    }

    fn try_next_u64(&mut self) -> Result<u64, Infallible> {
        Ok(self.0.next_u64())
    }

    fn try_fill_bytes(&mut self, dst: &mut [u8]) -> Result<(), Infallible> {
        self.0.fill_bytes(dst);
        Ok(())
    }
}

impl<R: RngCore + CryptoRng + ?Sized> TryCryptoRng for Bridge<'_, R> {}

#[cfg(test)]
mod tests {
    use rand::{SeedableRng, rngs::StdRng};
    use voleith::rand_core::Rng;

    use super::*;

    /// The same requests give the same values through the bridge and leave the generator in the
    /// same place.
    #[test]
    fn requests_go_through() {
        let mut direct = StdRng::seed_from_u64(0x6272_6964);
        let mut inner = direct.clone();
        for n in [0usize, 1, 16, 32, 33, 257] {
            let (mut a, mut b) = (vec![0u8; n], vec![0u8; n]);
            direct.fill_bytes(&mut a);
            Rng::fill_bytes(&mut Bridge(&mut inner), &mut b);
            assert_eq!(a, b);
            assert_eq!(direct.next_u32(), Rng::next_u32(&mut Bridge(&mut inner)));
            assert_eq!(direct.next_u64(), Rng::next_u64(&mut Bridge(&mut inner)));
        }
        assert_eq!(direct, inner);
    }
}
