//! Sampling helpers shared by the instantiations.
//!
//! The paper samples several values from `Z_p^* = Z_p \ {0}` (the `Tag_DDH` key, the `Σ-PS`
//! re-randomizer `r` and blinding exponent `u`, ...): [`nonzero_scalar`]. The masks of the sigma
//! protocols are drawn by [`random_scalar`], the sampler that `draft-irtf-cfrg-sigma-protocols-04`
//! recommends (§2.2).

use crate::wipe::Secret;
use rand_core::{CryptoRng, RngCore};

use crate::{curve::ScalarField, hash::duplex_sponge::ns};

/// `Group.random_scalar(rng)` of `draft-irtf-cfrg-sigma-protocols-04` (§2.2): `N_s + 16` bytes
/// from `rng`, read as a little-endian integer and reduced modulo `p`, which is `DecodeField` of
/// `draft-irtf-cfrg-fiat-shamir-04` (Appendix A.1.2), the reduction the Sigma draft recommends.
/// For uniform bytes the output is within statistical distance `2^-128` of uniform on `Z_p`.
///
/// The masks of [`crate::sigma::protocol::commit`] come from here, so that a prover fed with the
/// seeded generator of the draft's test vectors (Appendix A.1) draws the draft's nonces. The
/// buffer is wiped after use.
pub(crate) fn random_scalar<F, R>(rng: &mut R) -> F
where
    F: ScalarField,
    R: RngCore + CryptoRng + ?Sized,
{
    let mut buf = Secret::new(vec![0u8; ns::<F>() + 16]);
    rng.fill_bytes(&mut buf);
    F::reduce_le(&buf)
}

/// `x ← Z_p^*`: a uniform non-zero field element.
///
/// Implementation note: rejection sampling on top of [`ScalarField::uniform`], which is itself
/// exact rejection sampling (random bytes, the bits above the bit length of `p` cleared, retry
/// while the value is `≥ p`). The output is therefore exactly uniform on `F \ {0}` for a uniform
/// `rng`, and the loop repeats with probability `1/p` per iteration. Whether it repeated reveals
/// only that a draw was zero, nothing about the output.
pub(crate) fn nonzero_scalar<F, R>(rng: &mut R) -> F
where
    F: ScalarField,
    R: RngCore + CryptoRng + ?Sized,
{
    loop {
        let x = F::uniform(rng);
        if !bool::from(x.is_zero()) {
            return x;
        }
    }
}

#[cfg(test)]
mod tests {
    use ff::Field;
    use rand_core::{CryptoRng, Error, RngCore};

    use super::*;
    use crate::curve::Scalar as Fr;

    /// Yields all-zero output for the first `zeros` bytes-requests, then counts upwards.
    struct ZeroThenCounter {
        zero_calls: usize,
        counter: u64,
    }

    impl RngCore for ZeroThenCounter {
        fn next_u32(&mut self) -> u32 {
            self.next_u64() as u32
        }

        fn next_u64(&mut self) -> u64 {
            if self.zero_calls > 0 {
                self.zero_calls -= 1;
                0
            } else {
                self.counter += 1;
                self.counter
            }
        }

        fn fill_bytes(&mut self, dest: &mut [u8]) {
            for chunk in dest.chunks_mut(8) {
                let bytes = self.next_u64().to_le_bytes();
                chunk.copy_from_slice(&bytes[..chunk.len()]);
            }
        }

        fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), Error> {
            self.fill_bytes(dest);
            Ok(())
        }
    }

    // Test-only marker: the sampler's bound asks for a `CryptoRng`.
    impl CryptoRng for ZeroThenCounter {}

    /// The zero element is really skipped: an RNG whose first outputs encode `0 ∈ F` must not
    /// make the sampler return zero.
    #[test]
    fn zero_is_rejected() {
        // Control: with this RNG, plain `ScalarField::uniform` returns zero.
        let mut rng = ZeroThenCounter {
            zero_calls: 4,
            counter: 0,
        };
        assert!(bool::from(Fr::uniform(&mut rng).is_zero()));

        let mut rng = ZeroThenCounter {
            zero_calls: 4,
            counter: 0,
        };
        let x: Fr = nonzero_scalar(&mut rng);
        assert!(!bool::from(x.is_zero()));
    }
}
