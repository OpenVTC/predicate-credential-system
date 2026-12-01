//! The ciphersuite identifiers that enter the tag of a Fiat–Shamir proof.
//!
//! `draft-irtf-cfrg-sigma-protocols-04` ("Sigma -04") defines its non-interactive argument over
//! ONE prime-order group, and §5.1 requires the tag to contain the flavor marker and the
//! ciphersuite identifier of §8 verbatim. Its only pairing-friendly ciphersuite is
//! `sigma-proofs_Shake128_BLS12381`: the group `G_1` of BLS12-381 with the codecs of §8.2 and the
//! SHAKE128 duplex sponge of `draft-irtf-cfrg-fiat-shamir-04`. Every other relation this crate
//! proves is outside the draft and carries an identifier of this crate, which never contains the
//! draft's identifier:
//!
//! | the relation | identifier | defined by |
//! |---|---|---|
//! | equations over `G_1` of BLS12-381 only ([`GroupRelation`] over `G_1`, a [`PairingRelation`] without `G_2` and `G_T` equations) | `sigma-proofs_Shake128_BLS12381` | Sigma -04 §8.2 |
//! | equations over `G_2` of BLS12-381 only ([`GroupRelation`]) | `pcs-sigma-group_Shake128_BLS12381G2` | this crate |
//! | equations over `G_T` of BLS12-381 only ([`GroupRelation`]) | `pcs-sigma-group_Shake128_BLS12381GT` | this crate |
//! | a [`PairingRelation`] over BLS12-381 with a `G_2` or a `G_T` equation (the extension, [`crate::sigma::relation`]) | `pcs-sigma-pairing_Shake128_BLS12381` | this crate |
//!
//! The single-group relations over `G_2` and `G_T` follow the draft byte for byte (the same
//! `SerializeLinearRelation`, `DeriveChallenge` and compact NARG string) with that group's codec
//! ([`crate::sigma::codec`]). Only the identifier differs.
//!
//! Each group and each pairing carries its identifier: [`PrimeGroup::SUITE_ID`] and
//! [`Pairing::SUITE_ID`] ([`crate::curve`]), so that a relation over a group that this crate
//! does not know cannot be built (an earlier version named such groups by a digest of their
//! description, for tests over BN254).
//!
//! [`GroupRelation`]: crate::sigma::GroupRelation
//! [`PairingRelation`]: crate::sigma::PairingRelation

use crate::curve::{Pairing, PrimeGroup};

/// The ciphersuite identifier of Sigma -04 §8.2: `G_1` of BLS12-381, SHAKE128.
pub const SIGMA_BLS12381: &str = "sigma-proofs_Shake128_BLS12381";

/// The prefix of this crate's identifiers of single-group relations outside the draft.
pub const GROUP_PREFIX: &str = "pcs-sigma-group_Shake128_";

/// The prefix of this crate's identifiers of the pairing extension.
pub const PAIRING_PREFIX: &str = "pcs-sigma-pairing_Shake128_";

/// The identifier of a single-group relation over `G` (module docs).
#[must_use]
pub fn group_suite<G: PrimeGroup>() -> String {
    G::SUITE_ID.to_owned()
}

/// The identifier of a relation of the pairing extension over `E` (module docs).
#[must_use]
pub fn pairing_suite<E: Pairing>() -> String {
    E::SUITE_ID.to_owned()
}

#[cfg(test)]
mod tests {
    use group::Group;

    use super::*;
    use crate::{
        curve::{Bls12_381, G1Projective, G2Projective, Gt, ScalarField},
        sigma::codec::{element_len, scalar_len},
    };

    #[test]
    fn the_groups_of_bls12_381_have_their_names() {
        assert_eq!(
            group_suite::<G1Projective>(),
            "sigma-proofs_Shake128_BLS12381"
        );
        assert_eq!(
            group_suite::<G2Projective>(),
            "pcs-sigma-group_Shake128_BLS12381G2"
        );
        assert_eq!(group_suite::<Gt>(), "pcs-sigma-group_Shake128_BLS12381GT");
        assert_eq!(
            pairing_suite::<Bls12_381>(),
            "pcs-sigma-pairing_Shake128_BLS12381"
        );
    }

    /// The draft's identifier is claimed for `G_1` of BLS12-381 alone, and the identifiers of this
    /// crate never contain it.
    #[test]
    fn only_g1_of_bls12_381_claims_the_draft_identifier() {
        let others = [
            group_suite::<G2Projective>(),
            group_suite::<Gt>(),
            pairing_suite::<Bls12_381>(),
        ];
        for id in &others {
            assert!(!id.contains(SIGMA_BLS12381), "{id}");
            assert!(id.is_ascii() && !id.contains("-ctx-"), "{id}");
        }
        // pairwise distinct
        for (i, a) in others.iter().enumerate() {
            for b in &others[i + 1..] {
                assert_ne!(a, b);
            }
        }
    }

    /// The decimal digits of a big-endian integer.
    fn decimal(be: &[u8]) -> String {
        let mut digits = Vec::new();
        let mut n = be.to_vec();
        while n.iter().any(|b| *b != 0) {
            let mut rem = 0u32;
            for b in &mut n {
                let cur = (rem << 8) | u32::from(*b);
                *b = (cur / 10) as u8;
                rem = cur % 10;
            }
            digits.push(char::from(b'0' + rem as u8));
        }
        digits.iter().rev().collect()
    }

    /// The draft's identifier names the group whose generator §8.2.1 prints, with 48-byte elements
    /// and the order of §8.2.1: `G_1` of `bls12_381_plus` encodes exactly that.
    #[test]
    fn g1_is_the_group_of_section_8_2_1() {
        let hex: String = G1Projective::generator()
            .encoded()
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        assert_eq!(
            hex,
            "97f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb"
        );
        assert_eq!(element_len::<G1Projective>(), 48);
        assert_eq!(scalar_len::<<G1Projective as Group>::Scalar>(), 32);
        // order() of §8.2.1, in decimal
        assert_eq!(
            decimal(&<G1Projective as Group>::Scalar::modulus_be()),
            "52435875175126190479447740508185965837690552500527637822603658699938581184513"
        );
    }
}
