//! `Tag_Hash` (paper, `sec:inst-tag-hash`, "A hash-based tag for post-quantum use"): the keyed hash
//! `TagEval(k, x) = H_tag(k ‖ x)` with key space `K = {0,1}^λ`, domain `X = {0,1}^{2λ}` and range
//! `T = {0,1}^{3λ}`, λ = 128, the tag of the instantiation `Σ-UOV` (feature `uov`).
//!
//! `H_tag` is SHAKE256 under the fixed label `PCS/HTAG` (8 bytes):
//!
//! ```text
//! H_tag(k ‖ x) = SHAKE256("PCS/HTAG" ‖ k ‖ x)[0..48]      input: 8 + 16 + 32 = 56 bytes
//! ```
//!
//! The input fits in one block of SHAKE256 (136 bytes), so a tag is one Keccak-f\[1600\] call,
//! which the proofs of the instantiation evaluate in zero knowledge
//! (`crate::pcreds::uov::relations`). Its length, 56 bytes, differs from the lengths of every
//! other input of SHAKE256 in `Σ-UOV` (module `crate::pcreds::uov::base`, "Hash functions"), so
//! no input of one role is an input of another.
//!
//! What the paper proves (Lemma `lem:tag-hash`), with `H_tag` modeled as a random oracle: key
//! uniqueness, except with probability below `2^−λ` per point, and weak pseudorandomness with
//! advantage at most `Q/2^λ + ℓ²/2^{2λ+1}` for `Q` oracle queries and `ℓ` tags. The proofs are
//! about the circuit of SHAKE256: treating the same function as a random oracle and as a circuit
//! is the usual heuristic step ("The modeling step").

use rand_core::{CryptoRng, RngCore};
use shake::{
    Shake256,
    digest::{ExtendableOutput, Update, XofReader},
};
use subtle::ConstantTimeEq;
use zeroize::Zeroize;
#[cfg(feature = "zeroize")]
use zeroize::ZeroizeOnDrop;

use super::KIPRF;

/// The label of `H_tag`.
pub const H_TAG_LABEL: &[u8; 8] = b"PCS/HTAG";
/// Bytes of a key, `λ/8`.
pub const KEY_BYTES: usize = 16;
/// Bytes of a point, `2λ/8`.
pub const POINT_BYTES: usize = 32;
/// Bytes of a tag, `3λ/8`.
pub const TAG_BYTES: usize = 48;

/// A key of `Tag_Hash`, `k ∈ {0,1}^λ`, also the user key `usk` of `Σ-UOV`. Wiped on drop (with the
/// feature `zeroize`), and compared in constant time.
#[derive(Clone, Zeroize)]
#[cfg_attr(feature = "zeroize", derive(ZeroizeOnDrop))]
pub struct HashTagKey(pub(crate) [u8; KEY_BYTES]);

impl PartialEq for HashTagKey {
    /// Without an early exit.
    fn eq(&self, other: &Self) -> bool {
        bool::from(self.0.ct_eq(&other.0))
    }
}

impl Eq for HashTagKey {}

impl HashTagKey {
    /// The key of 16 bytes.
    #[must_use]
    pub fn from_bytes(bytes: [u8; KEY_BYTES]) -> Self {
        Self(bytes)
    }

    /// The key's bytes (secret).
    #[must_use]
    pub fn as_bytes(&self) -> &[u8; KEY_BYTES] {
        &self.0
    }
}

impl core::fmt::Debug for HashTagKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str("HashTagKey(<redacted>)")
    }
}

/// A tag of `Tag_Hash`, `t ∈ {0,1}^{3λ}`: every 48-byte string is in the range `T`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct HashTag(pub(crate) [u8; TAG_BYTES]);

impl HashTag {
    /// Bytes of the encoding.
    pub const BYTES: usize = TAG_BYTES;

    /// The tag of 48 bytes.
    #[must_use]
    pub fn from_bytes(bytes: [u8; TAG_BYTES]) -> Self {
        Self(bytes)
    }

    /// The tag's bytes.
    #[must_use]
    pub fn as_bytes(&self) -> &[u8; TAG_BYTES] {
        &self.0
    }
}

impl core::fmt::Debug for HashTag {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "HashTag(")?;
        for b in &self.0[..8] {
            write!(f, "{b:02x}")?;
        }
        f.write_str("..)")
    }
}

/// `H_tag(k ‖ x)` (module docs).
#[must_use]
pub fn h_tag(key: &[u8; KEY_BYTES], point: &[u8; POINT_BYTES]) -> [u8; TAG_BYTES] {
    #[cfg(feature = "constant-time")]
    let _dit = side_channel_toolkit::dit::DitGuard::new();
    let mut h = Shake256::default();
    h.update(H_TAG_LABEL);
    h.update(key);
    h.update(point);
    let mut out = [0u8; TAG_BYTES];
    h.finalize_xof().read(&mut out);
    out
}

/// `Tag_Hash` (module docs). A marker: the function has no public parameters.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TagHash;

impl KIPRF for TagHash {
    type Key = HashTagKey;
    type Input = [u8; POINT_BYTES];
    type Output = HashTag;

    /// A uniform 16-byte key, one request of the generator.
    fn keygen<R: RngCore + CryptoRng + ?Sized>(&self, rng: &mut R) -> HashTagKey {
        // Filled in place, so that no unwiped copy of the key is left on the stack by the move.
        let mut key = HashTagKey([0u8; KEY_BYTES]);
        rng.fill_bytes(&mut key.0);
        key
    }

    /// Defined everywhere.
    fn eval(&self, key: &HashTagKey, input: &[u8; POINT_BYTES]) -> Option<HashTag> {
        Some(HashTag(h_tag(&key.0, input)))
    }
}

#[cfg(test)]
mod tests {
    use rand::{SeedableRng, rngs::StdRng};

    use super::*;

    /// The byte layout of the input: one SHAKE256 call over label ‖ key ‖ point, which an
    /// independent concatenation reproduces.
    #[test]
    fn the_tag_is_shake256_of_label_key_point() {
        let key = [0x11u8; KEY_BYTES];
        let point = [0x22u8; POINT_BYTES];
        let mut input = H_TAG_LABEL.to_vec();
        input.extend_from_slice(&key);
        input.extend_from_slice(&point);
        assert_eq!(input.len(), 56);
        let mut expected = [0u8; TAG_BYTES];
        let mut h = Shake256::default();
        h.update(&input);
        h.finalize_xof().read(&mut expected);
        assert_eq!(h_tag(&key, &point), expected);
    }

    /// Distinct keys give distinct tags on samples, and the tag depends on the point.
    #[test]
    fn keys_and_points_change_the_tag() {
        let mut rng = StdRng::seed_from_u64(0x7461_6768);
        let tag = TagHash;
        let point = [7u8; POINT_BYTES];
        let tags: Vec<HashTag> = (0..64)
            .map(|_| tag.eval(&tag.keygen(&mut rng), &point).unwrap())
            .collect();
        for i in 0..tags.len() {
            for j in i + 1..tags.len() {
                assert_ne!(tags[i], tags[j]);
            }
        }
        let k = tag.keygen(&mut rng);
        assert_ne!(tag.eval(&k, &[0; 32]), tag.eval(&k, &[1; 32]));
        assert_eq!(format!("{k:?}"), "HashTagKey(<redacted>)");
    }
}
