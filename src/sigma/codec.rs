//! The byte encodings of the Fiat–Shamir transform: how counts, scalars and group elements are
//! written into the serialized instance, the serialized commitment and the NARG string
//! (`draft-irtf-cfrg-sigma-protocols-04`, "Sigma -04" below, and
//! `draft-irtf-cfrg-fiat-shamir-04`, "FS -04").
//!
//! | value | bytes | source |
//! |---|---|---|
//! | a count or an index `n` | `LE(n, 4)`: four bytes, little-endian, refused for `n ≥ 2^32` | Sigma -04 §3.6 |
//! | a scalar `s ∈ Z_p` | `I2OSP(s, N_s)`: `N_s` bytes, big-endian (`N_s = 32` for BLS12-381), decoded from exactly `N_s` bytes and refused for `s ≥ p` | Sigma -04 §8.2.2 |
//! | a group element | its canonical encoding ([`crate::curve`]), decoded with full validation | see below |
//!
//! The group encodings, per group of BLS12-381:
//!
//! * `G_1`: the compressed 48-byte encoding of `draft-irtf-cfrg-pairing-friendly-curves-15`,
//!   §5.3 and §5.4, with vectors in its Appendix D.1 (the ZCash format: the x-coordinate
//!   big-endian, with the compression, infinity and sign flags in the three top bits of the first
//!   byte, the identity as `0xc0` and 47 zero bytes), which is `serialize` of Sigma -04 §8.2.1
//!   (`N_e = 48`). `bls12_381_plus` writes exactly these bytes, and its validated decoding refuses
//!   a cleared compression flag, an x-coordinate `≥ q`, a point off the curve and a point outside
//!   `G_1`. `tests/ietf_vectors.rs` runs the Sigma draft's adversarial vectors for each of these.
//! * `G_2`: the compressed 96-byte encoding of the same sections (`x = x_0 + x_1 u` as
//!   `x_1 ‖ x_0`, each big-endian, flags in the first byte). This crate's extension uses it. The
//!   Sigma draft does not define a ciphersuite over `G_2`.
//! * `G_T`: an element of the subgroup of order `p` of `F_{q^12}^*` as `SerializeField(a, q, 12)`,
//!   the default field serialization of FS -04 Appendix A.2.4: its 12 coordinates over `F_q`,
//!   each `LE(a_i, 48)`, in the order of the tower basis `F_{q^2} = F_q[u]/(u² + 1)`,
//!   `F_{q^6} = F_{q^2}[v]/(v³ − (u + 1))`, `F_{q^12} = F_{q^6}[w]/(w² − v)` (coordinates
//!   `c0.c0.c0, c0.c0.c1, c0.c1.c0, …, c1.c2.c1`), 576 bytes, as arkworks writes them. Only this
//!   crate's extension uses it.

use ark_serialize::SerializationError;

use crate::{
    curve::{PrimeGroup, ScalarField},
    error::Error,
    hash::duplex_sponge::ns,
};

/// `N_s`: the length of a serialized scalar of `F` (32 for the scalar field of BLS12-381).
#[must_use]
pub fn scalar_len<F: ScalarField>() -> usize {
    ns::<F>()
}

/// Appends `I2OSP(s, N_s)`, the big-endian encoding of the canonical representative of `s`
/// (Sigma -04 §8.2.2, `serialize`).
pub fn write_scalar<F: ScalarField>(out: &mut Vec<u8>, scalar: &F) {
    scalar.write_be(out);
}

/// `I2OSP(s, N_s)` as a vector.
#[must_use]
pub fn scalar_to_bytes<F: ScalarField>(scalar: &F) -> Vec<u8> {
    let mut out = Vec::with_capacity(scalar_len::<F>());
    write_scalar(&mut out, scalar);
    out
}

/// `deserialize` of Sigma -04 §8.2.2 for exactly `N_s` bytes: `OS2IP(bytes)`, and `None` unless
/// the length is `N_s` and the value is below `p`. One scalar has one encoding.
#[must_use]
pub fn scalar_from_bytes<F: ScalarField>(bytes: &[u8]) -> Option<F> {
    F::read_be(bytes)
}

/// Reads the next scalar (`N_s` bytes, strict) from the front of `input`.
pub(crate) fn read_scalar<F: ScalarField>(input: &mut &[u8]) -> Option<F> {
    let n = scalar_len::<F>();
    if input.len() < n {
        return None;
    }
    let (head, rest) = input.split_at(n);
    let value = scalar_from_bytes(head)?;
    *input = rest;
    Some(value)
}

/// Appends `LE(n, 4)` (Sigma -04 §3.6).
///
/// # Errors
/// [`Error::InvalidInstance`] for `n ≥ 2^32`, which no valid instance has (§3.5, check 1).
pub(crate) fn write_count(out: &mut Vec<u8>, n: usize) -> Result<(), Error> {
    let n =
        u32::try_from(n).map_err(|_| Error::InvalidInstance("a count or index of 2^32 or more"))?;
    out.extend_from_slice(&n.to_le_bytes());
    Ok(())
}

/// Reads `LE(n, 4)` from the front of `input`.
pub(crate) fn read_count(input: &mut &[u8]) -> Option<usize> {
    let (head, rest) = input.split_first_chunk::<4>()?;
    *input = rest;
    usize::try_from(u32::from_le_bytes(*head)).ok()
}

/// `N_e`: the length of the encoding of an element of `G` (48, 96 and 576 for `G_1`, `G_2` and
/// `G_T` of BLS12-381): [`PrimeGroup::ENCODED_LEN`].
#[must_use]
pub fn element_len<G: PrimeGroup>() -> usize {
    G::ENCODED_LEN
}

/// Appends the encoding of a group element (module docs).
///
/// # Errors
/// None: every element has an encoding. The `Result` keeps the interface of the callers.
pub(crate) fn write_element<G: PrimeGroup>(out: &mut Vec<u8>, element: &G) -> Result<(), Error> {
    element.write_encoded(out);
    Ok(())
}

/// Decodes exactly one group element from `bytes`, with full validation (on the curve, in the
/// prime-order subgroup, canonical).
///
/// # Errors
/// [`Error::Serialization`] for an invalid encoding or a length other than `N_e`.
pub(crate) fn element_from_bytes<G: PrimeGroup>(bytes: &[u8]) -> Result<G, Error> {
    G::read_encoded(bytes).ok_or_else(|| SerializationError::InvalidData.into())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::curve::{Bls12_381, G1Projective, G2Projective, Gt, Pairing, Scalar as Fr};

    /// `G_T` elements are written as `SerializeField(a, q, 12)` of FS -04 Appendix A.2.4: the 12
    /// coordinates in the tower basis, each `LE(a_i, 48)`. `bls12_381_plus` writes the same
    /// coordinates in the same order big-endian (`Gt::to_bytes`).
    #[test]
    fn gt_elements_are_the_default_field_serialization_of_their_coordinates() {
        let gt = Bls12_381::pairing(
            &(G1Projective::GENERATOR * Fr::from(3u64)),
            &(G2Projective::GENERATOR * Fr::from(5u64)),
        );
        let mut ours = Vec::new();
        write_element(&mut ours, &gt).unwrap();
        let mut by_coordinates: Vec<u8> = Vec::new();
        for coordinate in gt.to_bytes().as_chunks::<48>().0 {
            by_coordinates.extend(coordinate.iter().rev().copied());
        }
        assert_eq!(ours, by_coordinates);
        assert_eq!(ours.len(), 576);
        assert_eq!(element_len::<Gt>(), 576);
        // A known answer, independent of `Gt::to_bytes`: the encoding of e(3·g1, 5·g2) computed
        // by the arkworks implementation this crate used before 0.2.0 (12 coordinates of
        // arkworks' tower basis, each `LE(a_i, 48)`). The comparison above repeats what
        // `write_element` does, so it alone would not notice a release of `bls12_381_plus` that
        // reorders `Gt::to_bytes`; that would silently change every `G_T` statement in the
        // Fiat–Shamir transcripts of the pairing extension.
        let known: String = [
        "2a8d0e8698fc36dd275a16fd06a738c4d0f277202e8e7b86ee44f4191d3861eb71125d4b94d6aaf198041f4a6a07a012",
        "f279bdf5c12113957c322d43a5acbeb97b89a641be17761d4842a6481bb571ea8dd030a7eecbf0c9ab5038e2ee9e650a",
        "b2bba36f1af382d1cbcb6b86c2de1454bf77f45da4fed2781c9bd9cddbadc3e2253955d22dda4f3b03022faa49be6a0a",
        "89de125179d16be38e70f218652c4d852a24d40846456b88d7e6e537b0b4c4c86f4d6ce6a814284c3652abd09f056216",
        "374a1af96c486b5b70ec0dfdd5cfbbd5ec36734bb1a35ff01ca3bfcc033db4bbd7be423d9e6191d668ef9a8024af7613",
        "6846a8af234ff89a269548ddb4ab85be8e47874dc2f15f755e48d1474f2ac9c6c02cf0a1d8b9cc8e1b98a908b2650406",
        "62529618cdcaff2dc568fa370dcde37c11ceff26cea8ec182289b5e0a8cfd75d6e311b80b80334d96d9782dbacb1c40c",
        "c4c4a81bde941e12a6c0f9bdfa462cac6700a129002a79f691d3ad06c29beff9fa2b0904cc0aea9c26f9a2a2f583a216",
        "90fcd5181a3f4e792b422f883f19705fd1199aabf84c05867158487445ec788cb1adf6d988ee05591bc22d9ac7921f07",
        "bd4f5a8709394682384f5d0276e4023a22397c2ec2a511cdc71baecbd508eeda19a1b0b0deb97c4b8eda81a1df4df30c",
        "70b973ed203a7a743aa452972466279c9ccd81e3a84dbed7556ac3b6d3eeb1d2fb11cf434d47c6ea48caf7d6cde6d90a",
        "4efcb8865942f4127d00fd5b52a2d564d8014ef04e66c7efef9d7c5fcee5e4af11f021f1733c3dc8b462304e00c42a0b",
        ]
        .concat();
        let hex: String = ours.iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(hex, known);
        // the identity is the field element 1: the first coordinate 1, the others 0
        let mut identity = Vec::new();
        write_element(&mut identity, &Gt::IDENTITY).unwrap();
        assert!(identity[0] == 1 && identity[1..].iter().all(|b| *b == 0));
    }

    #[test]
    fn element_lengths_of_bls12_381() {
        assert_eq!(element_len::<G1Projective>(), 48);
        assert_eq!(element_len::<G2Projective>(), 96);
    }

    #[test]
    fn scalars_are_big_endian_and_strict() {
        let x = Fr::from(0x0102_0304u64);
        let bytes = scalar_to_bytes(&x);
        assert_eq!(bytes.len(), 32);
        assert_eq!(bytes[28..], [1, 2, 3, 4]);
        assert!(bytes[..28].iter().all(|b| *b == 0));
        assert_eq!(scalar_from_bytes::<Fr>(&bytes), Some(x));
        // p − 1 is the largest canonical value, p and 2^256 − 1 are refused
        let largest = scalar_to_bytes(&-Fr::ONE);
        assert_eq!(scalar_from_bytes::<Fr>(&largest), Some(-Fr::ONE));
        let p = Fr::modulus_be();
        assert_eq!(scalar_from_bytes::<Fr>(&p), None);
        assert_eq!(scalar_from_bytes::<Fr>(&[0xff; 32]), None);
        // exactly N_s bytes
        assert_eq!(scalar_from_bytes::<Fr>(&bytes[1..]), None);
        assert_eq!(
            scalar_from_bytes::<Fr>(&[bytes.clone(), vec![0]].concat()),
            None
        );
        let mut input = &[bytes.clone(), vec![7]].concat()[..];
        assert_eq!(read_scalar::<Fr>(&mut input), Some(x));
        assert_eq!(input, [7]);
    }

    #[test]
    fn counts_are_four_bytes_little_endian() {
        let mut out = Vec::new();
        write_count(&mut out, 0x0102_0304).unwrap();
        assert_eq!(out, [4, 3, 2, 1]);
        assert_eq!(
            write_count(&mut out, 1 << 32),
            Err(Error::InvalidInstance("a count or index of 2^32 or more"))
        );
        let mut input = &[4u8, 3, 2, 1, 9][..];
        assert_eq!(read_count(&mut input), Some(0x0102_0304));
        assert_eq!(input, [9]);
        assert_eq!(read_count(&mut &[1u8, 2, 3][..]), None);
    }
}
