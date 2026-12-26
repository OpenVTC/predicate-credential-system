//! The credential base `Σ-UOV` (paper, `sec:inst-base-uov`): the helper signs a hash commitment
//! `C = H_com(usk ‖ ρ)` to the user key with a UOV signature (uov-Ip of the round-3
//! specification, crate `uov`), and a credential `(s, salt, ρ)` verifies iff
//!
//! ```text
//! P(s) = Hash(H_com(usk ‖ ρ) ‖ salt)
//! ```
//!
//! for the public quadratic map `P` of `hvk`. `ReRand` returns the empty encoding: the whole
//! credential is a witness of the possession proofs.
//!
//! | paper | here | bytes |
//! |---|---|---|
//! | `usk` (also the key of `Tag_Hash`) | [`HashTagKey`] | 16 |
//! | `ρ` | [`UovTape`] | 16 |
//! | `C = H_com(usk ‖ ρ)` | [`UovRequest`] | 32 |
//! | `σ̂ = (s, salt)` | [`UovPreCredential`] | 119 + 16 = 135 |
//! | `σ = (s, salt, ρ)` | [`UovCredential`] | 151 |
//! | `hvk` | [`UovVerificationKey`] (the compressed public key) | 46,591 |
//! | `sk` | [`UovSigningKey`] (stored as its seed) | 32 |
//!
//! # Hash functions
//!
//! Every hash is SHAKE256 on one block (at most 135 bytes of input), so that each evaluation in a
//! proof is one Keccak-f\[1600\] call. The byte layouts:
//!
//! | role | input | input bytes | output bytes |
//! |---|---|---|---|
//! | `H_com(usk ‖ ρ)` | `"PCS/HCOM" ‖ usk ‖ ρ` | 8 + 16 + 16 = 40 | 32 |
//! | `H_tag(k ‖ x)` ([`crate::kiprf::hash`]) | `"PCS/HTAG" ‖ k ‖ x` | 8 + 16 + 32 = 56 | 48 |
//! | `Hash(C ‖ salt)` (the UOV target, fixed by the specification) | `C ‖ salt` | 32 + 16 = 48 | 45 |
//! | the vinegar vectors of `BlindIssue` (the specification) | `C ‖ salt ‖ sk_seed ‖ ctr` | 32 + 16 + 32 + 1 = 81 | 74 |
//! | the expansion of the signing key (the specification) | `sk_seed` | 32 | 16 + 3,330 |
//!
//! The lengths are pairwise distinct, so no input of one role equals an input of another,
//! whatever `C` a malicious user chooses: modeled as a random oracle, SHAKE256 then gives
//! independent oracles for the roles. (The protocol's `H_id` and `H_req` are SHA-256 transcripts
//! under their own domain tags, [`crate::hash::Transcript`], and are not evaluated in proofs.)
//!
//! # What the security argument assumes
//!
//! * One-more unforgeability (`lem:base-uov` (d)) reduces to the EUF-CMA security of UOV as
//!   specified, plus collision resistance of `H_com`. The specification proves EUF-CMA only for
//!   the variant salt-UOV, in the random-oracle model (its Thm. 1). This code implements the
//!   recommended variant, for which the specification states that all known attacks apply to
//!   both but gives no reduction.
//! * Issuance simulatability (`lem:base-uov` (b)) needs the hiding of `H_com`, argued with
//!   `H_com` as a random oracle, while the proofs are about its circuit (the modeling step).
//! * Correctness fails only if all 256 vinegar vectors give a singular system, about `q^−256`
//!   under the specification's heuristic.

use core::fmt;
use std::sync::Arc;

use ark_serialize::{
    CanonicalDeserialize, CanonicalSerialize, Compress, Read, SerializationError, Valid, Validate,
    Write,
};
use rand_core::{CryptoRng, RngCore};
use shake::{
    Shake256,
    digest::{ExtendableOutput, Update, XofReader},
};
use side_channel_toolkit::wipe::Secret;
use subtle::ConstantTimeEq;
use uov::{
    CompressedPublicKey, Params, PublicKey, SALT_BYTES, SK_SEED_BYTES, SecretKey, Signature,
};
#[cfg(feature = "zeroize")]
use zeroize::ZeroizeOnDrop;
use zeroize::{Zeroize, Zeroizing};

use super::rng::Bridge;
use crate::{error::Error, kiprf::hash::HashTagKey};

/// The UOV parameter set of `Σ-UOV`: uov-Ip, `(q, n, m) = (256, 119, 45)`.
pub const PARAMS: Params = Params::IP;
/// The label of `H_com`.
pub const H_COM_LABEL: &[u8; 8] = b"PCS/HCOM";
/// Bytes of a request `C` (`2λ/8`).
pub const REQUEST_BYTES: usize = 32;
/// Bytes of the issuance randomness `ρ` (`λ/8`).
pub const TAPE_BYTES: usize = 16;
/// Bytes of the preimage `s` (`n`).
pub const S_BYTES: usize = 119;
/// Bytes of the target `t` (`m`).
pub const TARGET_BYTES: usize = 45;

/// `H_com(usk ‖ ρ)` (module docs).
#[must_use]
pub fn h_com(usk: &[u8; 16], rho: &[u8; TAPE_BYTES]) -> [u8; REQUEST_BYTES] {
    #[cfg(feature = "constant-time")]
    let _dit = side_channel_toolkit::dit::DitGuard::new();
    let mut h = Shake256::default();
    h.update(H_COM_LABEL);
    h.update(usk);
    h.update(rho);
    let mut out = [0u8; REQUEST_BYTES];
    h.finalize_xof().read(&mut out);
    out
}

/// `Hash(C ‖ salt)`, the UOV target (`m` field elements).
#[must_use]
pub fn target(request: &[u8; REQUEST_BYTES], salt: &[u8; SALT_BYTES]) -> [u8; TARGET_BYTES] {
    uov::target(&PARAMS, request, salt)
        .try_into()
        .expect("45 bytes")
}

/// Writes exactly `bytes`.
fn write_raw<W: Write>(mut writer: W, bytes: &[u8]) -> Result<(), SerializationError> {
    writer.write_all(bytes)?;
    Ok(())
}

/// Implements the canonical encoding of a type that is a fixed-length byte string.
macro_rules! fixed_bytes_encoding {
    ($ty:ty, $len:expr, $to:expr, $from:expr) => {
        impl CanonicalSerialize for $ty {
            fn serialize_with_mode<W: Write>(
                &self,
                writer: W,
                _compress: Compress,
            ) -> Result<(), SerializationError> {
                let to: fn(&$ty) -> Zeroizing<Vec<u8>> = $to;
                write_raw(writer, &to(self))
            }

            fn serialized_size(&self, _compress: Compress) -> usize {
                $len
            }
        }

        impl Valid for $ty {
            const TRIVIAL_CHECK: bool = true;

            fn check(&self) -> Result<(), SerializationError> {
                Ok(())
            }
        }

        impl CanonicalDeserialize for $ty {
            fn deserialize_with_mode<R: Read>(
                mut reader: R,
                _compress: Compress,
                _validate: Validate,
            ) -> Result<Self, SerializationError> {
                // Read straight into the wiped buffer: a by-value read would leave an unwiped
                // copy of a secret encoding (`ρ`, the credential) on the stack.
                let mut bytes = Secret::new([0u8; $len]);
                reader.read_exact(&mut *bytes)?;
                let from: fn(&[u8; $len]) -> Result<$ty, SerializationError> = $from;
                from(&bytes)
            }
        }
    };
}

/// The helper's verification key `hvk`: the compressed UOV public key `pk_seed ‖ P3`, with its
/// expansion `P1 ‖ P2 ‖ P3` and its digest computed when the key is made or decoded. Every
/// string of 46,591 bytes is a key: `V_pp` is the whole key space, as in the box ("the set of all
/// such tuples"). Encoding: the 46,591 bytes. Equality compares them.
#[derive(Clone)]
pub struct UovVerificationKey {
    compressed: CompressedPublicKey,
    expanded: Arc<PublicKey>,
    digest: [u8; 32],
}

impl UovVerificationKey {
    /// Bytes of the encoding.
    pub const BYTES: usize = PARAMS.compressed_pk_bytes();

    /// The key of a compressed public key (expands it, about 30 µs).
    #[must_use]
    pub fn from_compressed(compressed: CompressedPublicKey) -> Self {
        let expanded = Arc::new(compressed.expand());
        let mut h = Shake256::default();
        h.update(b"PCS/UOV-HVK");
        h.update(&compressed.to_bytes());
        let mut digest = [0u8; 32];
        h.finalize_xof().read(&mut digest);
        Self {
            compressed,
            expanded,
            digest,
        }
    }

    /// The compressed public key.
    #[must_use]
    pub fn compressed(&self) -> &CompressedPublicKey {
        &self.compressed
    }

    /// The expanded public key: the coefficients of `P`.
    #[must_use]
    pub fn expanded(&self) -> &PublicKey {
        &self.expanded
    }

    /// `SHAKE256("PCS/UOV-HVK" ‖ hvk)[0..32]`, which binds the proofs' statements to the key.
    #[must_use]
    pub fn digest(&self) -> &[u8; 32] {
        &self.digest
    }
}

impl PartialEq for UovVerificationKey {
    fn eq(&self, other: &Self) -> bool {
        self.compressed == other.compressed
    }
}

impl Eq for UovVerificationKey {}

impl fmt::Debug for UovVerificationKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "UovVerificationKey(")?;
        for b in &self.digest[..8] {
            write!(f, "{b:02x}")?;
        }
        f.write_str("..)")
    }
}

impl CanonicalSerialize for UovVerificationKey {
    fn serialize_with_mode<W: Write>(
        &self,
        writer: W,
        _compress: Compress,
    ) -> Result<(), SerializationError> {
        write_raw(writer, &self.compressed.to_bytes())
    }

    fn serialized_size(&self, _compress: Compress) -> usize {
        Self::BYTES
    }
}

impl Valid for UovVerificationKey {
    const TRIVIAL_CHECK: bool = true;

    fn check(&self) -> Result<(), SerializationError> {
        Ok(())
    }
}

impl CanonicalDeserialize for UovVerificationKey {
    fn deserialize_with_mode<R: Read>(
        mut reader: R,
        _compress: Compress,
        _validate: Validate,
    ) -> Result<Self, SerializationError> {
        let mut bytes = vec![0u8; Self::BYTES];
        reader.read_exact(&mut bytes)?;
        let compressed = CompressedPublicKey::from_bytes(&PARAMS, &bytes)
            .map_err(|_| SerializationError::InvalidData)?;
        Ok(Self::from_compressed(compressed))
    }
}

/// The helper's issuing key `sk`: the expanded UOV secret key (the specification's `sk_t`),
/// stored as its 32-byte seed (the pkc-skc format) and expanded again when decoded (about
/// 0.5 ms). Wiped on drop.
// No `Drop` impl of its own: `uov::SecretKey` has one that wipes the seed, `O`, `P1` and `S`
// (with `uov/zeroize`, which the feature `zeroize` turns on), so the drop glue of this wrapper
// already wipes the key.
#[derive(Clone, Zeroize)]
pub struct UovSigningKey(SecretKey);

#[cfg(feature = "zeroize")]
impl ZeroizeOnDrop for UovSigningKey {}

impl UovSigningKey {
    /// Bytes of the encoding.
    pub const BYTES: usize = SK_SEED_BYTES;

    /// The UOV secret key.
    #[must_use]
    pub fn secret(&self) -> &SecretKey {
        &self.0
    }
}

impl fmt::Debug for UovSigningKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("UovSigningKey(<redacted>)")
    }
}

fixed_bytes_encoding!(
    UovSigningKey,
    SK_SEED_BYTES,
    |sk| Zeroizing::new(sk.0.seed().to_vec()),
    |bytes| Ok(UovSigningKey(SecretKey::from_seed(&PARAMS, bytes)))
);

/// The request `C = H_com(usk ‖ ρ)`. Public, and every 32-byte string is a request.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct UovRequest(pub(crate) [u8; REQUEST_BYTES]);

impl UovRequest {
    /// Bytes of the encoding.
    pub const BYTES: usize = REQUEST_BYTES;

    /// The request of 32 bytes.
    #[must_use]
    pub fn from_bytes(bytes: [u8; REQUEST_BYTES]) -> Self {
        Self(bytes)
    }

    /// Its bytes.
    #[must_use]
    pub fn as_bytes(&self) -> &[u8; REQUEST_BYTES] {
        &self.0
    }
}

impl fmt::Debug for UovRequest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "UovRequest(")?;
        for b in &self.0[..8] {
            write!(f, "{b:02x}")?;
        }
        f.write_str("..)")
    }
}

fixed_bytes_encoding!(
    UovRequest,
    REQUEST_BYTES,
    |r| Zeroizing::new(r.0.to_vec()),
    |bytes| Ok(UovRequest(*bytes))
);

/// The issuance randomness `ρ`, kept by the requester from `PrepareIssue` to `Unblind`. Wiped
/// on drop, and compared in constant time.
#[derive(Clone, Zeroize)]
#[cfg_attr(feature = "zeroize", derive(ZeroizeOnDrop))]
pub struct UovTape(pub(crate) [u8; TAPE_BYTES]);

impl PartialEq for UovTape {
    /// Without an early exit.
    fn eq(&self, other: &Self) -> bool {
        bool::from(self.0.ct_eq(&other.0))
    }
}

impl Eq for UovTape {}

impl UovTape {
    /// Bytes of the encoding.
    pub const BYTES: usize = TAPE_BYTES;

    /// A fresh `ρ`: one request of 16 bytes.
    pub fn sample<R: RngCore + CryptoRng + ?Sized>(rng: &mut R) -> Self {
        // Filled in place, so that no unwiped copy of `ρ` is left on the stack by the move.
        let mut tape = Self([0u8; TAPE_BYTES]);
        rng.fill_bytes(&mut tape.0);
        tape
    }

    /// The tape of 16 bytes.
    #[must_use]
    pub fn from_bytes(bytes: [u8; TAPE_BYTES]) -> Self {
        Self(bytes)
    }

    /// Its bytes (secret).
    #[must_use]
    pub fn as_bytes(&self) -> &[u8; TAPE_BYTES] {
        &self.0
    }
}

impl fmt::Debug for UovTape {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("UovTape(<redacted>)")
    }
}

fixed_bytes_encoding!(
    UovTape,
    TAPE_BYTES,
    |t| Zeroizing::new(t.0.to_vec()),
    |bytes| Ok(UovTape(*bytes))
);

/// The pre-credential `σ̂ = (s, salt)`, the helper's UOV signature on `C`. Public to the helper,
/// who made it, but to anyone else as secret as the credential, which holds the same `s`: wiped
/// on drop, and compared in constant time. Encoding `s ‖ salt` (135 bytes, the signature format
/// of the specification).
#[derive(Clone)]
pub struct UovPreCredential(pub(crate) Signature);

impl PartialEq for UovPreCredential {
    /// Without an early exit, as for [`UovCredential`]: a derived comparison of the signature
    /// would leak, through its timing, how much of the secret `s` two pre-credentials share.
    /// The length of `s` is public (`n` of the parameter set).
    fn eq(&self, other: &Self) -> bool {
        bool::from(self.0.s().ct_eq(other.0.s()) & self.0.salt().ct_eq(other.0.salt()))
    }
}

impl Eq for UovPreCredential {}

impl Drop for UovPreCredential {
    fn drop(&mut self) {
        if cfg!(feature = "zeroize") {
            self.0.zeroize();
        }
    }
}

#[cfg(feature = "zeroize")]
impl ZeroizeOnDrop for UovPreCredential {}

impl UovPreCredential {
    /// Bytes of the encoding.
    pub const BYTES: usize = PARAMS.signature_bytes();

    /// The signature.
    #[must_use]
    pub fn signature(&self) -> &Signature {
        &self.0
    }
}

impl fmt::Debug for UovPreCredential {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "UovPreCredential(salt ")?;
        for b in &self.0.salt()[..8] {
            write!(f, "{b:02x}")?;
        }
        f.write_str("..)")
    }
}

fixed_bytes_encoding!(
    UovPreCredential,
    PARAMS.signature_bytes(),
    |p| Zeroizing::new(p.0.to_bytes()),
    |bytes| Signature::from_bytes(&PARAMS, bytes)
        .map(UovPreCredential)
        .map_err(|_| SerializationError::InvalidData)
);

/// The credential `σ = (s, salt, ρ)`. Secret: wiped on drop, and compared in constant time.
/// Encoding `s ‖ salt ‖ ρ` (151 bytes).
#[derive(Clone)]
pub struct UovCredential {
    pub(crate) s: [u8; S_BYTES],
    pub(crate) salt: [u8; SALT_BYTES],
    pub(crate) rho: [u8; TAPE_BYTES],
}

impl UovCredential {
    /// Bytes of the encoding.
    pub const BYTES: usize = S_BYTES + SALT_BYTES + TAPE_BYTES;

    /// The preimage `s`.
    #[must_use]
    pub fn s(&self) -> &[u8; S_BYTES] {
        &self.s
    }

    /// The salt.
    #[must_use]
    pub fn salt(&self) -> &[u8; SALT_BYTES] {
        &self.salt
    }

    /// The issuance randomness `ρ`.
    #[must_use]
    pub fn rho(&self) -> &[u8; TAPE_BYTES] {
        &self.rho
    }
}

impl Zeroize for UovCredential {
    fn zeroize(&mut self) {
        self.s.zeroize();
        self.salt.zeroize();
        self.rho.zeroize();
    }
}

impl Drop for UovCredential {
    fn drop(&mut self) {
        if cfg!(feature = "zeroize") {
            self.zeroize();
        }
    }
}

impl PartialEq for UovCredential {
    /// Without an early exit.
    fn eq(&self, other: &Self) -> bool {
        bool::from(
            self.s.ct_eq(&other.s) & self.salt.ct_eq(&other.salt) & self.rho.ct_eq(&other.rho),
        )
    }
}

impl Eq for UovCredential {}

#[cfg(feature = "zeroize")]
impl ZeroizeOnDrop for UovCredential {}

impl fmt::Debug for UovCredential {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("UovCredential(<redacted>)")
    }
}

fixed_bytes_encoding!(
    UovCredential,
    S_BYTES + SALT_BYTES + TAPE_BYTES,
    |c| {
        let mut out = Zeroizing::new(Vec::with_capacity(UovCredential::BYTES));
        out.extend_from_slice(&c.s);
        out.extend_from_slice(&c.salt);
        out.extend_from_slice(&c.rho);
        out
    },
    |bytes| Ok(UovCredential {
        s: bytes[..S_BYTES].try_into().expect("119 bytes"),
        salt: bytes[S_BYTES..S_BYTES + SALT_BYTES]
            .try_into()
            .expect("16 bytes"),
        rho: bytes[S_BYTES + SALT_BYTES..].try_into().expect("16 bytes"),
    })
);

/// The algorithms of the box "`Σ-UOV` credential base".
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SigmaUov;

impl SigmaUov {
    /// `KeyGen`: UOV key generation of the specification (one 32-byte request for the seed).
    pub fn keygen<R: RngCore + CryptoRng + ?Sized>(
        rng: &mut R,
    ) -> (UovVerificationKey, UovSigningKey) {
        let pair = uov::keygen(&PARAMS, &mut Bridge(rng));
        (
            UovVerificationKey::from_compressed(pair.public),
            UovSigningKey(pair.secret),
        )
    }

    /// Whether `sk` is the issuing key of `vk`.
    #[must_use]
    pub fn key_pair_matches(vk: &UovVerificationKey, sk: &UovSigningKey) -> bool {
        sk.0.public_key() == vk.compressed
    }

    /// `PrepareIssue(usk; ρ) = H_com(usk ‖ ρ)`. Never `⊥`.
    #[must_use]
    pub fn prepare_issue(usk: &HashTagKey, tape: &UovTape) -> UovRequest {
        UovRequest(h_com(usk.as_bytes(), &tape.0))
    }

    /// `BlindIssue(sk, C)`: the UOV signature on the 32-byte message `C` (one 16-byte request
    /// for the salt).
    ///
    /// # Errors
    /// [`Error::InvalidIssuanceEncoding`] if all 256 vinegar vectors fail (`⊥`).
    pub fn blind_issue<R: RngCore + CryptoRng + ?Sized>(
        sk: &UovSigningKey,
        request: &UovRequest,
        rng: &mut R,
    ) -> Result<UovPreCredential, Error> {
        sk.0.sign(&request.0, &mut Bridge(rng))
            .map(UovPreCredential)
            .map_err(|_| Error::InvalidIssuanceEncoding)
    }

    /// `Verify(hvk, usk, σ)`: `P(s) = Hash(H_com(usk ‖ ρ) ‖ salt)`, compared in constant time,
    /// as both sides are secret.
    #[must_use]
    pub fn verify(vk: &UovVerificationKey, usk: &HashTagKey, cred: &UovCredential) -> bool {
        #[cfg(feature = "constant-time")]
        let _dit = side_channel_toolkit::dit::DitGuard::new();
        let request = Secret::new(h_com(usk.as_bytes(), &cred.rho));
        let t = Secret::new(target(&request, &cred.salt));
        let image = Secret::new(vk.expanded.eval(&cred.s));
        // the verdict is public (`ctgrind`)
        side_channel_toolkit::ctgrind::declassify(bool::from(image.ct_eq(&t[..])))
    }

    /// `Unblind(hvk, usk, σ̂, ρ)`: attaches `ρ` and checks `Verify`.
    ///
    /// # Errors
    /// [`Error::InvalidPreCredential`] if the result does not verify.
    pub fn unblind(
        vk: &UovVerificationKey,
        usk: &HashTagKey,
        pre: &UovPreCredential,
        tape: &UovTape,
    ) -> Result<UovCredential, Error> {
        let cred = UovCredential {
            s: pre
                .0
                .s()
                .try_into()
                .map_err(|_| Error::InvalidPreCredential)?,
            salt: *pre.0.salt(),
            rho: tape.0,
        };
        if Self::verify(vk, usk, &cred) {
            Ok(cred)
        } else {
            Err(Error::InvalidPreCredential)
        }
    }
}

#[cfg(test)]
mod tests {
    use rand::{Rng, SeedableRng, rngs::StdRng};

    use super::*;
    use crate::serialization::{from_bytes, to_bytes};

    fn usk(rng: &mut StdRng) -> HashTagKey {
        HashTagKey::from_bytes(rng.r#gen())
    }

    #[test]
    fn issuance_flow_and_sizes() {
        let mut rng = StdRng::seed_from_u64(0x7375_6f76);
        let (vk, sk) = SigmaUov::keygen(&mut rng);
        assert!(SigmaUov::key_pair_matches(&vk, &sk));
        let user = usk(&mut rng);
        let tape = UovTape::sample(&mut rng);
        let request = SigmaUov::prepare_issue(&user, &tape);
        let pre = SigmaUov::blind_issue(&sk, &request, &mut rng).unwrap();
        let cred = SigmaUov::unblind(&vk, &user, &pre, &tape).unwrap();
        assert!(SigmaUov::verify(&vk, &user, &cred));
        assert_eq!(to_bytes(&vk).unwrap().len(), 46_591);
        assert_eq!(to_bytes(&sk).unwrap().len(), 32);
        assert_eq!(to_bytes(&request).unwrap().len(), 32);
        assert_eq!(to_bytes(&tape).unwrap().len(), 16);
        assert_eq!(to_bytes(&pre).unwrap().len(), 135);
        assert_eq!(to_bytes(&cred).unwrap().len(), 151);
        // round trips
        assert_eq!(
            from_bytes::<UovVerificationKey>(&to_bytes(&vk).unwrap()).unwrap(),
            vk
        );
        let sk2: UovSigningKey = from_bytes(&to_bytes(&sk).unwrap()).unwrap();
        assert!(SigmaUov::key_pair_matches(&vk, &sk2));
        assert_eq!(
            from_bytes::<UovCredential>(&to_bytes(&cred).unwrap()).unwrap(),
            cred
        );
        assert_eq!(
            from_bytes::<UovPreCredential>(&to_bytes(&pre).unwrap()).unwrap(),
            pre
        );
    }

    /// The malicious inputs of M4: a response that does not verify, a credential for another
    /// key, another helper key, another tape.
    #[test]
    fn credentials_bind_key_tape_and_helper() {
        let mut rng = StdRng::seed_from_u64(0x7375_6f77);
        let (vk, sk) = SigmaUov::keygen(&mut rng);
        let (other_vk, _) = SigmaUov::keygen(&mut rng);
        let user = usk(&mut rng);
        let tape = UovTape::sample(&mut rng);
        let request = SigmaUov::prepare_issue(&user, &tape);
        let pre = SigmaUov::blind_issue(&sk, &request, &mut rng).unwrap();
        // a tampered response does not unblind
        let mut bytes = to_bytes(&pre).unwrap();
        bytes[0] ^= 1;
        let bad: UovPreCredential = from_bytes(&bytes).unwrap();
        assert_eq!(
            SigmaUov::unblind(&vk, &user, &bad, &tape),
            Err(Error::InvalidPreCredential)
        );
        // a signature on another request (another user's) does not unblind for this user
        let other_user = usk(&mut rng);
        let other_request = SigmaUov::prepare_issue(&other_user, &tape);
        let other_pre = SigmaUov::blind_issue(&sk, &other_request, &mut rng).unwrap();
        assert_eq!(
            SigmaUov::unblind(&vk, &user, &other_pre, &tape),
            Err(Error::InvalidPreCredential)
        );
        let cred = SigmaUov::unblind(&vk, &user, &pre, &tape).unwrap();
        assert!(!SigmaUov::verify(&vk, &other_user, &cred));
        assert!(!SigmaUov::verify(&other_vk, &user, &cred));
        let mut moved = cred.clone();
        moved.rho[0] ^= 1;
        assert!(!SigmaUov::verify(&vk, &user, &moved));
        // the encodings of the wrong length are refused
        assert!(from_bytes::<UovCredential>(&[0u8; 150]).is_err());
        assert!(from_bytes::<UovVerificationKey>(&vec![0u8; 46_590]).is_err());
    }

    /// The equalities of the secrets, without an early exit, still see every field, and a
    /// credential changed in one byte does not verify.
    #[test]
    fn secrets_differ_in_any_byte() {
        let mut rng = StdRng::seed_from_u64(0x7375_6f78);
        let (vk, sk) = SigmaUov::keygen(&mut rng);
        let user = usk(&mut rng);
        let tape = UovTape::sample(&mut rng);
        let request = SigmaUov::prepare_issue(&user, &tape);
        let pre = SigmaUov::blind_issue(&sk, &request, &mut rng).unwrap();
        let cred = SigmaUov::unblind(&vk, &user, &pre, &tape).unwrap();
        assert_eq!(cred, cred.clone());
        let flips: [fn(&mut UovCredential); 4] = [
            |c| c.s[0] ^= 1,
            |c| c.s[S_BYTES - 1] ^= 1,
            |c| c.salt[SALT_BYTES - 1] ^= 1,
            |c| c.rho[TAPE_BYTES - 1] ^= 1,
        ];
        for flip in flips {
            let mut other = cred.clone();
            flip(&mut other);
            assert_ne!(cred, other);
            assert!(!SigmaUov::verify(&vk, &user, &other));
        }
        let mut other_tape = tape.clone();
        other_tape.0[TAPE_BYTES - 1] ^= 1;
        assert_eq!(tape, tape.clone());
        assert_ne!(tape, other_tape);
        let mut other_user = user.clone();
        other_user.0[0] ^= 1;
        assert_eq!(user, user.clone());
        assert_ne!(user, other_user);
        assert!(!SigmaUov::verify(&vk, &other_user, &cred));
    }

    /// The byte layout of `H_com` and the lengths of the hash inputs of the module docs.
    #[test]
    fn hash_layouts() {
        let usk = [1u8; 16];
        let rho = [2u8; 16];
        let mut input = H_COM_LABEL.to_vec();
        input.extend_from_slice(&usk);
        input.extend_from_slice(&rho);
        assert_eq!(input.len(), 40);
        let mut expected = [0u8; 32];
        let mut h = Shake256::default();
        h.update(&input);
        h.finalize_xof().read(&mut expected);
        assert_eq!(h_com(&usk, &rho), expected);
        let lengths = [40usize, 56, 48, 81, 32];
        for i in 0..lengths.len() {
            for j in i + 1..lengths.len() {
                assert_ne!(lengths[i], lengths[j]);
            }
            assert!(lengths[i] < 136);
        }
        assert_eq!(crate::kiprf::hash::H_TAG_LABEL.len() + 16 + 32, 56);
    }
}
