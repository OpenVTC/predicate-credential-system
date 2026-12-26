//! The post-quantum instantiation of `Π_PCreds` from multivariate signatures and hashes (paper,
//! `sec:inst-base-uov` with `sec:inst-tag-hash`): the credential base `Σ-UOV` ([`base`]) with
//! the tag `Tag_Hash` ([`crate::kiprf::hash`]), and VOLE-in-the-head proofs (crate `voleith`) for
//! the four relations of the protocol (`relations`), as the [`Backend`] [`UovBackend`]. Feature
//! `uov`.
//!
//! | paper | here |
//! |---|---|
//! | `pp_Σ = (q, n, m, H_com, Hash)` | constants of [`base`] (uov-Ip), [`UovParams`] (the label and the variant) |
//! | `x_0 = H_id(⟨hvk⟩)`, `x_Q = H_req(⟨pp, hvk, id_Q, j_Q⟩)` in `X = {0,1}^{2λ}` | [`UovPoint`]: the 32-byte digest of the protocol's transcript of the oracle |
//! | the box "`Σ-UOV` credential base" | [`base::SigmaUov`] |
//! | `Tag_Hash`, `H_tag` | [`crate::kiprf::hash::TagHash`] |
//! | `R_Tag`, `R_att`, `R_iss`, `R_Possess` | `voleith` statements (`relations`) |
//! | "VOLE-in-the-head" proofs | `voleith` with a [`UovVariant`]: the VOLE parameters of FAEST-128s ([`Small`]) or FAEST-128f ([`Fast`]), those of version 2 of FAEST, with SHAKE256 constraints of degree 16, or of degree 2 ([`SmallDegree2`], [`FastDegree2`]) |
//!
//! # The objects (uov-Ip, [`Small`])
//!
//! | object | type | bytes |
//! |---|---|---|
//! | `usk` | [`HashTagKey`] | 16 |
//! | `id`, `t` | [`HashTag`] | 48 |
//! | `x` | [`UovPoint`] | 32 |
//! | `hvk`, `sk` | [`base::UovVerificationKey`], [`base::UovSigningKey`] | 46,591, 32 |
//! | `Ĉ = C` | [`base::UovRequest`] | 32 |
//! | `τ = ρ` | [`base::UovTape`] | 16 |
//! | `σ̂ = (s, salt)`, `σ = (s, salt, ρ)` | [`base::UovPreCredential`], [`base::UovCredential`] | 135, 151 |
//! | `σ*` | `()`, the empty encoding | 0 |
//! | `π_id`, `π_iss`, `π_att`, `π_prove` | [`UovProof`] | fixed per kind and variant ([`UovBackend::proof_bytes`]) |
//!
//! # The paper's instantiation
//!
//! The paper states `lem:base-uov` and `lem:tag-hash` and estimates the costs, without an
//! implementation. This code implements the box and the protocol on it, with VOLE-in-the-head
//! proofs (`voleith`) in four variants: [`Small`] and [`Fast`] with constraints of degree 16 (the
//! SHAKE256 layout of `voleith::gadgets::keccak`), [`SmallDegree2`] and [`FastDegree2`] with
//! constraints of degree 2.
//!
//! * **The hash functions.** Key uniqueness and pseudorandomness of `Tag_Hash` and the hiding and
//!   collision resistance of `H_com` are argued with SHAKE256 as a random oracle, while the proofs
//!   are about its circuit: the usual heuristic step.
//! * **Unforgeability** reduces to the EUF-CMA security of UOV and the collision resistance of
//!   `H_com` (`lem:base-uov` (d)). The specification proves EUF-CMA only for salt-UOV in the
//!   random-oracle model, and gives no reduction for the recommended variant implemented here.
//! * **Nothing here is audited.**
//!
//! # Implementation notes
//!
//! * **Points are digests.** The paper asks for `H_id` and `H_req` "2λ output bits of an
//!   extendable-output function under distinct labels". The points are the protocol's SHA-256
//!   transcripts under their own domain tags ([`crate::pcreds`] module `context`), 256 = 2λ bits,
//!   which play the same role when both are modeled as random oracles. `Tag_Hash` is defined at
//!   every point, and points compare by value.
//! * **`hvk` is checked by length only.** The paper's `V_pp` is the set of all tuples of
//!   upper-triangular matrices, and every 46,591-byte string decodes to a compressed key whose
//!   expansion is such a tuple (most have no oil space, which no verifier needs). The key is
//!   expanded when it is decoded or generated, and its digest enters every statement.
//! * **Honest provers check their witness first** (a credential that does not verify, a tag or a
//!   request that the key does not give), and `voleith` checks every constraint before it commits.
//! * **Fixed-length proofs.** A proof of a kind has one length under a variant, which every
//!   verifier and decoder checks before any work on it.
//! * **Fresh randomness**: every proof draws 32 bytes for `voleith`, every `BlindIssue` its salt,
//!   `KeyGen` its seed, `PrepareIssue` its `ρ`.
//! * **Side channels.** With the feature `constant-time` (on by default), as far as checked,
//!   neither crate has a branch or a memory address that depends on a secret, but the retry of
//!   signing on a singular system and the prover's refusal of an invalid witness: GF(2⁸) products
//!   use lookups in registers, GFNI's instructions or no tables, GF(2¹²⁸) products PMULL,
//!   PCLMULQDQ or integer multiplications, Keccak has no tables, secrets compare in constant time,
//!   and the computations on them run with Arm's DIT set where the processor has it
//!   (side-channel-toolkit's `dit`). `tests/ct_valgrind.rs` checks the protocol under Valgrind's
//!   Memcheck with every secret undefined, and `benches/dudect.rs` finds no dependence on the
//!   secrets on AArch64. Without the feature, nothing is claimed about the running time.
//! * **Wiping.** With the feature `zeroize` (on by default), secrets are wiped on drop,
//!   temporaries and the stack below signing and proving included. The places where secrets drive
//!   arithmetic are listed in `docs/constant-time.md`.

pub mod base;
pub(crate) mod relations;
mod rng;

use core::{fmt, marker::PhantomData};

use ark_serialize::{
    CanonicalDeserialize, CanonicalSerialize, Compress, Read, SerializationError, Valid, Validate,
    Write,
};
use rand_core::{CryptoRng, RngCore};
use subtle::ConstantTimeEq;
use voleith::{L128, Profile, Shape, gadgets::keccak::Layout};

use self::{
    base::{
        SigmaUov, UovCredential, UovPreCredential, UovRequest, UovSigningKey, UovTape,
        UovVerificationKey,
    },
    relations::{Offsets, Relation, WitnessInput, witness},
    rng::Bridge,
};
use super::{
    Protocol,
    backend::{AttestationStatement, Backend, IssuanceStatement, Leaf, ProofKind},
};
use crate::{
    error::Error,
    hash::Transcript,
    kiprf::{
        KIPRF,
        hash::{HashTag, HashTagKey, POINT_BYTES, TagHash, h_tag},
    },
};

/// A choice of the proof system's parameters: the VOLE profile and the SHAKE256 layout. Part of
/// the name of the instantiation, so two variants never share a `pp`.
pub trait UovVariant:
    Clone + Copy + fmt::Debug + Default + PartialEq + Eq + Send + Sync + 'static
{
    /// The VOLE parameters, at the security level `λ = 128`.
    const PROFILE: Profile<L128>;
    /// The committed states of the SHAKE256 evaluations.
    const LAYOUT: Layout;
    /// The name of the variant.
    const NAME: &'static str;
}

/// The small profile: the VOLE parameters of FAEST-128s (version 2 of FAEST), SHAKE256 constraints
/// of degree 16.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Small;

impl UovVariant for Small {
    const PROFILE: Profile<L128> = Profile::SMALL_V2;
    const LAYOUT: Layout = Layout::DEGREE_16;
    const NAME: &'static str = "faest-v2-128s/deg16";
}

/// The fast profile: the VOLE parameters of FAEST-128f (version 2 of FAEST), SHAKE256 constraints
/// of degree 16.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Fast;

impl UovVariant for Fast {
    const PROFILE: Profile<L128> = Profile::FAST_V2;
    const LAYOUT: Layout = Layout::DEGREE_16;
    const NAME: &'static str = "faest-v2-128f/deg16";
}

/// The small profile with SHAKE256 constraints of degree 2 (every intermediate state
/// committed): the configuration that `lem:base-uov` (e) and the degree-2 theorem of the
/// VOLEitH paper describe, with proofs about four times as long as [`Small`]'s.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SmallDegree2;

impl UovVariant for SmallDegree2 {
    const PROFILE: Profile<L128> = Profile::SMALL_V2;
    const LAYOUT: Layout = Layout::DEGREE_2;
    const NAME: &'static str = "faest-v2-128s/deg2";
}

/// The fast profile with SHAKE256 constraints of degree 2.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FastDegree2;

impl UovVariant for FastDegree2 {
    const PROFILE: Profile<L128> = Profile::FAST_V2;
    const LAYOUT: Layout = Layout::DEGREE_2;
    const NAME: &'static str = "faest-v2-128f/deg2";
}

/// The protocol over the UOV instantiation.
pub type UovProtocol<V = Small> = Protocol<UovBackend<V>>;

/// The version of the format of [`UovParams`].
pub const FORMAT_VERSION: u64 = 1;

/// The parameters of a deployment: its label. Everything else is a constant of the code
/// (uov-Ip, the hash labels) or of the variant (the profile and the layout), and the encoding
/// carries both so that a decoder of another build refuses it.
///
/// Encoding: `label` (LE64 length, bytes), then the format words (version, `n`, `m`, the
/// layout's degree and states, as LE64) and the variant's name (LE64 length, ASCII).
#[derive(Clone, PartialEq, Eq)]
pub struct UovParams<V: UovVariant> {
    label: Vec<u8>,
    variant: PhantomData<V>,
}

impl<V: UovVariant> UovParams<V> {
    /// The parameters of the deployment `label`.
    #[must_use]
    pub fn derive(label: &[u8]) -> Self {
        Self {
            label: label.to_vec(),
            variant: PhantomData,
        }
    }

    /// The deployment label.
    #[must_use]
    pub fn label(&self) -> &[u8] {
        &self.label
    }

    fn format() -> [u64; 5] {
        [
            FORMAT_VERSION,
            base::PARAMS.n() as u64,
            base::PARAMS.m() as u64,
            V::LAYOUT.degree() as u64,
            V::LAYOUT.committed_states() as u64,
        ]
    }
}

impl<V: UovVariant> fmt::Debug for UovParams<V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UovParams")
            .field("label", &String::from_utf8_lossy(&self.label))
            .field("variant", &V::NAME)
            .finish()
    }
}

impl<V: UovVariant> CanonicalSerialize for UovParams<V> {
    fn serialize_with_mode<W: Write>(
        &self,
        mut writer: W,
        compress: Compress,
    ) -> Result<(), SerializationError> {
        self.label.serialize_with_mode(&mut writer, compress)?;
        for word in Self::format() {
            writer.write_all(&word.to_le_bytes())?;
        }
        V::NAME
            .as_bytes()
            .to_vec()
            .serialize_with_mode(&mut writer, compress)
    }

    fn serialized_size(&self, compress: Compress) -> usize {
        self.label.serialized_size(compress)
            + 5 * 8
            + V::NAME.as_bytes().to_vec().serialized_size(compress)
    }
}

impl<V: UovVariant> Valid for UovParams<V> {
    const TRIVIAL_CHECK: bool = true;

    fn check(&self) -> Result<(), SerializationError> {
        Ok(())
    }
}

impl<V: UovVariant> CanonicalDeserialize for UovParams<V> {
    /// Strict: the format words and the variant must be this build's.
    fn deserialize_with_mode<R: Read>(
        mut reader: R,
        compress: Compress,
        validate: Validate,
    ) -> Result<Self, SerializationError> {
        let label = Vec::<u8>::deserialize_with_mode(&mut reader, compress, validate)?;
        for word in Self::format() {
            let mut le = [0u8; 8];
            reader.read_exact(&mut le)?;
            if u64::from_le_bytes(le) != word {
                return Err(SerializationError::InvalidData);
            }
        }
        let name = Vec::<u8>::deserialize_with_mode(&mut reader, compress, validate)?;
        if name != V::NAME.as_bytes() {
            return Err(SerializationError::InvalidData);
        }
        Ok(Self::derive(&label))
    }
}

/// A point of `X = {0,1}^{2λ}`: the 32-byte digest of the protocol's transcript of `H_id` or
/// `H_req` (module docs). Public. Encoding: the 32 bytes.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct UovPoint(pub [u8; POINT_BYTES]);

impl fmt::Debug for UovPoint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "UovPoint(")?;
        for b in &self.0[..8] {
            write!(f, "{b:02x}")?;
        }
        f.write_str("..)")
    }
}

/// Canonical encodings of the fixed-length types of `Tag_Hash` and of the point.
macro_rules! raw_bytes_encoding {
    ($ty:ty, $len:expr, $get:expr, $zero:expr, $get_mut:expr) => {
        impl CanonicalSerialize for $ty {
            fn serialize_with_mode<W: Write>(
                &self,
                mut writer: W,
                _compress: Compress,
            ) -> Result<(), SerializationError> {
                let get: fn(&$ty) -> &[u8; $len] = $get;
                writer.write_all(get(self))?;
                Ok(())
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
                // Read straight into the value: going through a by-value array would leave an
                // unwiped copy of a secret (`usk`) on the stack. A failed read drops the
                // partly filled value, which wipes itself if it holds a secret.
                let zero: fn() -> $ty = $zero;
                let get_mut: fn(&mut $ty) -> &mut [u8; $len] = $get_mut;
                let mut value = zero();
                reader.read_exact(get_mut(&mut value))?;
                Ok(value)
            }
        }
    };
}

raw_bytes_encoding!(
    UovPoint,
    POINT_BYTES,
    |p| &p.0,
    || UovPoint([0; POINT_BYTES]),
    |p| &mut p.0
);
raw_bytes_encoding!(
    HashTag,
    HashTag::BYTES,
    HashTag::as_bytes,
    || HashTag::from_bytes([0; HashTag::BYTES]),
    |t| &mut t.0
);
raw_bytes_encoding!(
    HashTagKey,
    16,
    HashTagKey::as_bytes,
    || HashTagKey::from_bytes([0; 16]),
    |k| &mut k.0
);

/// Bytes of the length prefix of the canonical encoding of a proof.
const LENGTH_BYTES: usize = 4;

/// A proof of `voleith`. Public.
///
/// Canonical encoding: `LE32(len) ‖ bytes`, bounded by the longest proof of the build
/// ([`UovProof::MAX_BYTES`]). The compact encoding of a known kind is the bytes alone, of the
/// kind's fixed length.
#[derive(Clone, PartialEq, Eq)]
pub struct UovProof(Vec<u8>);

impl UovProof {
    /// The largest length the canonical decoder accepts (any variant of this build).
    pub const MAX_BYTES: usize = 1 << 20;

    /// The proof bytes.
    #[must_use]
    pub fn as_bytes(&self) -> &[u8] {
        &self.0
    }

    /// The length of the proof, `|π|`.
    #[must_use]
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether the proof is empty (no proof of this crate is).
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

impl fmt::Debug for UovProof {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "UovProof({} bytes)", self.0.len())
    }
}

impl CanonicalSerialize for UovProof {
    fn serialize_with_mode<W: Write>(
        &self,
        mut writer: W,
        _compress: Compress,
    ) -> Result<(), SerializationError> {
        if self.0.len() > Self::MAX_BYTES {
            return Err(SerializationError::InvalidData);
        }
        // MAX_BYTES < 2^32: the cast is lossless
        writer.write_all(&(self.0.len() as u32).to_le_bytes())?;
        writer.write_all(&self.0)?;
        Ok(())
    }

    fn serialized_size(&self, _compress: Compress) -> usize {
        LENGTH_BYTES + self.0.len()
    }
}

impl Valid for UovProof {
    fn check(&self) -> Result<(), SerializationError> {
        if self.0.len() <= Self::MAX_BYTES {
            Ok(())
        } else {
            Err(SerializationError::InvalidData)
        }
    }
}

impl CanonicalDeserialize for UovProof {
    /// Refuses a length above [`UovProof::MAX_BYTES`] before it reads the proof, and allocates
    /// only as the input arrives.
    fn deserialize_with_mode<R: Read>(
        mut reader: R,
        _compress: Compress,
        _validate: Validate,
    ) -> Result<Self, SerializationError> {
        let mut length = [0u8; LENGTH_BYTES];
        reader.read_exact(&mut length)?;
        let length = u32::from_le_bytes(length) as usize;
        if length > Self::MAX_BYTES {
            return Err(SerializationError::InvalidData);
        }
        let mut bytes = Vec::new();
        reader
            .by_ref()
            .take(length as u64)
            .read_to_end(&mut bytes)?;
        if bytes.len() != length {
            return Err(SerializationError::IoError(std::io::Error::from(
                std::io::ErrorKind::UnexpectedEof,
            )));
        }
        Ok(Self(bytes))
    }
}

/// The [`Backend`] of the UOV instantiation: `Σ-UOV`, `Tag_Hash` and `voleith` proofs under the
/// variant `V` (module docs). A marker type.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct UovBackend<V: UovVariant = Small>(PhantomData<V>);

impl<V: UovVariant> UovBackend<V> {
    /// The length of a proof of `kind` under the variant `V`.
    #[must_use]
    pub fn proof_bytes(kind: ProofKind) -> usize {
        let bits = Offsets::of(kind, &V::LAYOUT).bits;
        Shape::new(V::PROFILE, bits, V::LAYOUT.degree())
            .expect("the relations have degree ≥ 2 and whole bytes")
            .proof_bytes()
    }

    fn prove_relation<R: RngCore + CryptoRng + ?Sized>(
        relation: &Relation<'_>,
        input: &WitnessInput<'_>,
        ctx: &[u8],
        rng: &mut R,
    ) -> Result<UovProof, Error> {
        let w = witness(relation.kind, &relation.layout, input);
        match voleith::prove(&V::PROFILE, relation, &w, ctx, &mut Bridge(rng)) {
            Ok(bytes) => Ok(UovProof(bytes)),
            Err(voleith::Error::WitnessDoesNotSatisfy(_)) => {
                Err(Error::WitnessDoesNotSatisfyRelation)
            }
            Err(e) => Err(Error::UovBackend(e.to_string())),
        }
    }

    fn verify_relation(relation: &Relation<'_>, ctx: &[u8], proof: &UovProof) -> Result<(), Error> {
        if proof.len() != Self::proof_bytes(relation.kind) {
            return Err(Error::InvalidProof);
        }
        voleith::verify(&V::PROFILE, relation, ctx, &proof.0).map_err(|_| Error::InvalidProof)
    }

    /// Whether `tag` is the tag of `usk` at `point`, compared in constant time.
    fn tag_matches(usk: &HashTagKey, point: &UovPoint, tag: &HashTag) -> Result<(), Error> {
        if side_channel_toolkit::ctgrind::declassify(bool::from(
            h_tag(usk.as_bytes(), &point.0).ct_eq(tag.as_bytes()),
        )) {
            Ok(())
        } else {
            Err(Error::WitnessDoesNotSatisfyRelation)
        }
    }
}

impl<V: UovVariant> Backend for UovBackend<V> {
    type Params = UovParams<V>;
    type UserKey = HashTagKey;
    type Point = UovPoint;
    type Tag = HashTag;
    type VerificationKey = UovVerificationKey;
    type SigningKey = UovSigningKey;
    type Request = UovRequest;
    type IssuanceTape = UovTape;
    type PreCredential = UovPreCredential;
    type Credential = UovCredential;
    type Show = ();
    type Proof = UovProof;

    fn name() -> String {
        format!("UOV+Hash/{}", V::NAME)
    }

    fn setup(label: &[u8]) -> Result<UovParams<V>, Error> {
        Ok(UovParams::derive(label))
    }

    fn check_params(_params: &UovParams<V>) -> Result<(), Error> {
        Ok(())
    }

    fn identifier_point(_params: &UovParams<V>, transcript: &Transcript) -> UovPoint {
        UovPoint(transcript.digest())
    }

    fn request_point(_params: &UovParams<V>, transcript: &Transcript) -> UovPoint {
        UovPoint(transcript.digest())
    }

    fn tag_keygen<R: RngCore + CryptoRng + ?Sized>(
        _params: &UovParams<V>,
        rng: &mut R,
    ) -> HashTagKey {
        TagHash.keygen(rng)
    }

    fn tag(_params: &UovParams<V>, usk: &HashTagKey, point: &UovPoint) -> Option<HashTag> {
        // every tag of the protocol is sent, an identifier or the tag of an attestation: public
        // although a function of `usk` (`ctgrind`)
        TagHash.eval(usk, &point.0).map(|mut tag| {
            side_channel_toolkit::ctgrind::public(&mut tag.0);
            tag
        })
    }

    /// Every 48-byte string is in `T = {0,1}^{3λ}`.
    fn check_tag(
        _params: &UovParams<V>,
        _tag: &HashTag,
        _point: &UovPoint,
        _what: &'static str,
    ) -> Result<(), Error> {
        Ok(())
    }

    fn keygen<R: RngCore + CryptoRng + ?Sized>(
        _params: &UovParams<V>,
        rng: &mut R,
    ) -> (UovVerificationKey, UovSigningKey) {
        SigmaUov::keygen(rng)
    }

    /// The paper's `V_pp` holds the expansion of every decodable key, so every key passes.
    fn check_key(_params: &UovParams<V>, _vk: &UovVerificationKey) -> Result<(), Error> {
        Ok(())
    }

    fn key_pair_matches(
        _params: &UovParams<V>,
        vk: &UovVerificationKey,
        sk: &UovSigningKey,
    ) -> bool {
        SigmaUov::key_pair_matches(vk, sk)
    }

    fn prepare_issue<R: RngCore + CryptoRng + ?Sized>(
        _params: &UovParams<V>,
        _vk: &UovVerificationKey,
        usk: &HashTagKey,
        rng: &mut R,
    ) -> Result<(UovRequest, UovTape), Error> {
        let tape = UovTape::sample(rng);
        Ok((SigmaUov::prepare_issue(usk, &tape), tape))
    }

    fn blind_issue<R: RngCore + CryptoRng + ?Sized>(
        _params: &UovParams<V>,
        sk: &UovSigningKey,
        request: &UovRequest,
        rng: &mut R,
    ) -> Result<UovPreCredential, Error> {
        SigmaUov::blind_issue(sk, request, rng)
    }

    fn unblind(
        _params: &UovParams<V>,
        vk: &UovVerificationKey,
        usk: &HashTagKey,
        pre: &UovPreCredential,
        tau: &UovTape,
    ) -> Result<UovCredential, Error> {
        SigmaUov::unblind(vk, usk, pre, tau)
    }

    fn verify(
        _params: &UovParams<V>,
        vk: &UovVerificationKey,
        usk: &HashTagKey,
        cred: &UovCredential,
    ) -> bool {
        SigmaUov::verify(vk, usk, cred)
    }

    fn prove_tag<R: RngCore + CryptoRng + ?Sized>(
        _params: &UovParams<V>,
        tag: &HashTag,
        point: &UovPoint,
        usk: &HashTagKey,
        ctx: &[u8],
        rng: &mut R,
    ) -> Result<UovProof, Error> {
        Self::tag_matches(usk, point, tag)?;
        let relation = Relation {
            kind: ProofKind::Identifier,
            layout: V::LAYOUT,
            hvk: None,
            request: None,
            tag: Some((tag.as_bytes(), &point.0)),
        };
        let input = WitnessInput {
            usk,
            tape: None,
            cred: None,
            point: Some(&point.0),
        };
        Self::prove_relation(&relation, &input, ctx, rng)
    }

    fn check_tag_proof(
        _params: &UovParams<V>,
        tag: &HashTag,
        point: &UovPoint,
        ctx: &[u8],
        proof: &UovProof,
    ) -> Result<(), Error> {
        let relation = Relation {
            kind: ProofKind::Identifier,
            layout: V::LAYOUT,
            hvk: None,
            request: None,
            tag: Some((tag.as_bytes(), &point.0)),
        };
        Self::verify_relation(&relation, ctx, proof)
    }

    fn prove_attestation<R: RngCore + CryptoRng + ?Sized>(
        _params: &UovParams<V>,
        statement: &AttestationStatement<'_, Self>,
        usk: &HashTagKey,
        cred: &UovCredential,
        ctx: &[u8],
        rng: &mut R,
    ) -> Result<((), UovProof), Error> {
        if !SigmaUov::verify(statement.vk, usk, cred) {
            return Err(Error::WitnessDoesNotSatisfyRelation);
        }
        Self::tag_matches(usk, statement.point, statement.tag)?;
        let relation = Relation {
            kind: ProofKind::Attestation,
            layout: V::LAYOUT,
            hvk: Some(statement.vk),
            request: None,
            tag: Some((statement.tag.as_bytes(), &statement.point.0)),
        };
        let input = WitnessInput {
            usk,
            tape: None,
            cred: Some(cred),
            point: Some(&statement.point.0),
        };
        Ok(((), Self::prove_relation(&relation, &input, ctx, rng)?))
    }

    fn check_attestation_proof(
        _params: &UovParams<V>,
        statement: &AttestationStatement<'_, Self>,
        _show: &(),
        ctx: &[u8],
        proof: &UovProof,
    ) -> Result<(), Error> {
        // `σ*` is the empty encoding: no public check of `R_Possess` to run
        let relation = Relation {
            kind: ProofKind::Attestation,
            layout: V::LAYOUT,
            hvk: Some(statement.vk),
            request: None,
            tag: Some((statement.tag.as_bytes(), &statement.point.0)),
        };
        Self::verify_relation(&relation, ctx, proof)
    }

    fn prove_issuance<R: RngCore + CryptoRng + ?Sized>(
        _params: &UovParams<V>,
        statement: &IssuanceStatement<'_, Self>,
        usk: &HashTagKey,
        tau: &UovTape,
        ctx: &[u8],
        rng: &mut R,
    ) -> Result<UovProof, Error> {
        // the commitment of the witness against the statement's, in constant time
        let request = SigmaUov::prepare_issue(usk, tau);
        if !side_channel_toolkit::ctgrind::declassify(bool::from(
            request.0.ct_eq(&statement.request.0),
        )) {
            return Err(Error::WitnessDoesNotSatisfyRelation);
        }
        Self::tag_matches(usk, statement.x0, statement.id)?;
        let relation = Relation {
            kind: ProofKind::Issuance,
            layout: V::LAYOUT,
            hvk: Some(statement.vk),
            request: Some(statement.request.as_bytes()),
            tag: Some((statement.id.as_bytes(), &statement.x0.0)),
        };
        let input = WitnessInput {
            usk,
            tape: Some(tau.as_bytes()),
            cred: None,
            point: Some(&statement.x0.0),
        };
        Self::prove_relation(&relation, &input, ctx, rng)
    }

    fn check_issuance_proof(
        _params: &UovParams<V>,
        statement: &IssuanceStatement<'_, Self>,
        ctx: &[u8],
        proof: &UovProof,
    ) -> Result<(), Error> {
        // the public check of `Π_PrepareIssue`: every 32-byte string is a request
        let relation = Relation {
            kind: ProofKind::Issuance,
            layout: V::LAYOUT,
            hvk: Some(statement.vk),
            request: Some(statement.request.as_bytes()),
            tag: Some((statement.id.as_bytes(), &statement.x0.0)),
        };
        Self::verify_relation(&relation, ctx, proof)
    }

    fn prove_possession<R: RngCore + CryptoRng + ?Sized>(
        _params: &UovParams<V>,
        vk: &UovVerificationKey,
        usk: &HashTagKey,
        cred: &UovCredential,
        ctx: &[u8],
        rng: &mut R,
    ) -> Result<((), UovProof), Error> {
        if !SigmaUov::verify(vk, usk, cred) {
            return Err(Error::WitnessDoesNotSatisfyRelation);
        }
        let relation = Relation {
            kind: ProofKind::Possession,
            layout: V::LAYOUT,
            hvk: Some(vk),
            request: None,
            tag: None,
        };
        let input = WitnessInput {
            usk,
            tape: None,
            cred: Some(cred),
            point: None,
        };
        Ok(((), Self::prove_relation(&relation, &input, ctx, rng)?))
    }

    fn check_possession_proof(
        _params: &UovParams<V>,
        vk: &UovVerificationKey,
        _show: &(),
        ctx: &[u8],
        proof: &UovProof,
    ) -> Result<(), Error> {
        let relation = Relation {
            kind: ProofKind::Possession,
            layout: V::LAYOUT,
            hvk: Some(vk),
            request: None,
            tag: None,
        };
        Self::verify_relation(&relation, ctx, proof)
    }

    fn proof_compact_size(proof: &UovProof) -> usize {
        proof.len()
    }

    /// The exact sizes: a tag 48 bytes, `σ*` empty, `C` 32, `σ̂` 135, a proof its 4-byte length
    /// and the fixed length of its kind.
    fn max_leaf_bytes(leaf: Leaf) -> usize {
        match leaf {
            Leaf::Tag => HashTag::BYTES,
            Leaf::Show => 0,
            Leaf::Request => UovRequest::BYTES,
            Leaf::PreCredential => UovPreCredential::BYTES,
            Leaf::Proof(kind) => LENGTH_BYTES + Self::proof_bytes(kind),
        }
    }

    fn serialize_proof_compact<W: Write>(
        kind: ProofKind,
        proof: &UovProof,
        mut writer: W,
    ) -> Result<(), Error> {
        let expected = Self::proof_bytes(kind);
        if proof.len() != expected {
            return Err(Error::LengthMismatch {
                expected,
                actual: proof.len(),
            });
        }
        writer
            .write_all(&proof.0)
            .map_err(|e| Error::Serialization(e.to_string()))
    }

    fn deserialize_proof_compact<R: Read>(
        kind: ProofKind,
        mut reader: R,
    ) -> Result<UovProof, Error> {
        let mut bytes = vec![0u8; Self::proof_bytes(kind)];
        reader
            .read_exact(&mut bytes)
            .map_err(|e| Error::Serialization(e.to_string()))?;
        Ok(UovProof(bytes))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::serialization::{from_bytes, to_bytes};

    /// The proof lengths of both variants, against the size formula of `voleith`.
    #[test]
    fn proof_lengths() {
        for (kind, small, fast) in [
            (ProofKind::Identifier, 14_010, 19_748),
            (ProofKind::Issuance, 22_986, 32_804),
            (ProofKind::Possession, 24_823, 35_476),
            (ProofKind::Attestation, 33_623, 48_276),
        ] {
            assert_eq!(UovBackend::<Small>::proof_bytes(kind), small, "{kind:?}");
            assert_eq!(UovBackend::<Fast>::proof_bytes(kind), fast, "{kind:?}");
        }
        // The same lengths from the layout of the witnesses: the fixed fields (usk for π_id, usk
        // and ρ for π_iss, usk, ρ, salt, s and C′ for the others) and the committed states of
        // one, two, two or three hash evaluations, then voleith's proof: (τ − 1) corrections of
        // ℓ̂ bits, the masked witness, d − 1 masked coefficients, τ leaf commitments of 3λ bits
        // and T_open nodes, ũ of λ + 16 bits, chall3, iv_pre and the grinding counter.
        fn expected<V: UovVariant>(kind: ProofKind) -> usize {
            let (fixed, hashes) = match kind {
                ProofKind::Identifier => (16, 1),
                ProofKind::Issuance => (32, 2),
                ProofKind::Possession => (16 * 3 + 119 + 32, 2),
                ProofKind::Attestation => (16 * 3 + 119 + 32, 3),
            };
            let (p, d) = (V::PROFILE, V::LAYOUT.degree());
            let ell = fixed + hashes * V::LAYOUT.committed_bits() / 8;
            let lhat = ell + 16 * (d - 1) + 16 + 2;
            (p.tau() - 1) * lhat
                + ell
                + 16 * (d - 1)
                + 48 * p.tau()
                + 16 * p.t_open()
                + 18
                + 16
                + 16
                + 4
        }
        for kind in [
            ProofKind::Identifier,
            ProofKind::Issuance,
            ProofKind::Possession,
            ProofKind::Attestation,
        ] {
            assert_eq!(
                UovBackend::<Small>::proof_bytes(kind),
                expected::<Small>(kind)
            );
            assert_eq!(
                UovBackend::<Fast>::proof_bytes(kind),
                expected::<Fast>(kind)
            );
            assert_eq!(
                UovBackend::<SmallDegree2>::proof_bytes(kind),
                expected::<SmallDegree2>(kind)
            );
            assert_eq!(
                UovBackend::<FastDegree2>::proof_bytes(kind),
                expected::<FastDegree2>(kind)
            );
        }
        // degree 2, computed by hand from the same formula
        assert_eq!(
            UovBackend::<SmallDegree2>::proof_bytes(ProofKind::Identifier),
            53_346
        );
        assert_eq!(
            UovBackend::<SmallDegree2>::proof_bytes(ProofKind::Attestation),
            156_559
        );
        assert_eq!(
            UovBackend::<FastDegree2>::proof_bytes(ProofKind::Attestation),
            227_092
        );
    }

    #[test]
    fn parameters_belong_to_their_variant() {
        let small = UovParams::<Small>::derive(b"uov/params");
        let bytes = to_bytes(&small).unwrap();
        assert_eq!(from_bytes::<UovParams<Small>>(&bytes).unwrap(), small);
        assert!(from_bytes::<UovParams<Fast>>(&bytes).is_err());
        assert_ne!(UovBackend::<Small>::name(), UovBackend::<Fast>::name());
        let names = [
            UovBackend::<Small>::name(),
            UovBackend::<Fast>::name(),
            UovBackend::<SmallDegree2>::name(),
            UovBackend::<FastDegree2>::name(),
        ];
        for (i, a) in names.iter().enumerate() {
            for b in &names[i + 1..] {
                assert_ne!(a, b);
            }
        }
        assert!(from_bytes::<UovParams<SmallDegree2>>(&bytes).is_err());
        fn assert_send_sync<T: Send + Sync>() {}
        assert_send_sync::<UovParams<Small>>();
        assert_send_sync::<UovProtocol>();
    }
}
