//! The four relations of the protocol at `Σ-UOV` with `Tag_Hash`, as constraint systems of the
//! VOLE-in-the-head proof system `voleith` (paper, `sec:inst-base-uov`, "The argument system").
//!
//! | proof | public values | statement (the witness is everything else) | SHAKE256 calls |
//! |---|---|---|---|
//! | `π_id` | `id`, `x_0` | `id = H_tag(usk ‖ x_0)` | 1 |
//! | `π_iss` | `hvk`, `C`, `id`, `x_0` | `C = H_com(usk ‖ ρ) ∧ id = H_tag(usk ‖ x_0)` | 2 |
//! | `π_att` | `hvk`, `t`, `x` | `P(s) = Hash(H_com(usk ‖ ρ) ‖ salt) ∧ t = H_tag(usk ‖ x)` | 3 |
//! | `π_prove` | `hvk` | `P(s) = Hash(H_com(usk ‖ ρ) ‖ salt)` | 2 |
//!
//! # The witness
//!
//! One bit string, in this order, each part present when its relation needs it:
//!
//! | part | bits | in |
//! |---|---|---|
//! | `usk` | 128 | all |
//! | `ρ` | 128 | `π_iss`, `π_att`, `π_prove` |
//! | `salt` | 128 | `π_att`, `π_prove` |
//! | `s` | 952 | `π_att`, `π_prove` |
//! | `C′ = H_com(usk ‖ ρ)` | 256 | `π_att`, `π_prove` |
//! | the committed states of `H_com` | 1600 per state | `π_iss`, `π_att`, `π_prove` |
//! | the committed states of `Hash` | 1600 per state | `π_att`, `π_prove` |
//! | the committed states of `H_tag` | 1600 per state | `π_id`, `π_iss`, `π_att` |
//!
//! * **One `usk`.** The bits of `usk` are committed once and read by every clause, which binds
//!   the tag to the credential.
//! * **`C′` and the target stay hidden** in `π_att` and `π_prove`: `C′` is committed, and the
//!   target bits are outputs of the `Hash` gadget, used inside the UOV constraint only.
//! * **`C′` is committed** because it feeds the second hash: as an output of the first it would
//!   have the degree of the layout, and its products in the next permutation would exceed it.
//! * **The UOV equation** is one constraint, the `m` equations combined with coefficients from
//!   the challenge `chall2` ([`voleith::gadgets::uov`]).
//! * **Context binding**: the protocol's context is the proof system's context string, absorbed
//!   into `µ` with the statement ([`voleith::proof`]). The statement's encoding names the relation,
//!   the layout, the digest of `hvk` and the public values.

use side_channel_toolkit::wipe::Secret;
use voleith::{
    Challenge, Eval, Level, Statement, Val,
    gadgets::{
        keccak::{self, Byte, Layout},
        uov,
    },
};

use super::base::{
    H_COM_LABEL, PARAMS, S_BYTES, TARGET_BYTES, UovCredential, UovVerificationKey, h_com,
};
use crate::{
    kiprf::hash::{H_TAG_LABEL, HashTagKey, POINT_BYTES, TAG_BYTES},
    pcreds::ProofKind,
};

/// The bit offsets of the parts of a witness (module docs).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Offsets {
    pub rho: Option<usize>,
    pub salt: Option<usize>,
    pub s: Option<usize>,
    pub c_prime: Option<usize>,
    pub hcom: Option<usize>,
    pub hash: Option<usize>,
    pub htag: Option<usize>,
    pub bits: usize,
}

impl Offsets {
    pub(crate) fn of(kind: ProofKind, layout: &Layout) -> Self {
        let states = layout.committed_bits();
        let (has_rho, has_cred, has_tag) = match kind {
            ProofKind::Identifier => (false, false, true),
            ProofKind::Issuance => (true, false, true),
            ProofKind::Possession => (true, true, false),
            ProofKind::Attestation => (true, true, true),
        };
        let mut next = 128;
        let mut take = |present: bool, bits: usize| {
            present.then(|| {
                let at = next;
                next += bits;
                at
            })
        };
        let rho = take(has_rho, 128);
        let salt = take(has_cred, 128);
        let s = take(has_cred, 8 * S_BYTES);
        let c_prime = take(has_cred, 256);
        let hcom = take(has_rho, states);
        let hash = take(has_cred, states);
        let htag = take(has_tag, states);
        Self {
            rho,
            salt,
            s,
            c_prime,
            hcom,
            hash,
            htag,
            bits: next,
        }
    }
}

/// The public values of one of the four relations.
pub(crate) struct Relation<'a> {
    pub kind: ProofKind,
    pub layout: Layout,
    /// `hvk`, for `π_iss`, `π_att` and `π_prove`.
    pub hvk: Option<&'a UovVerificationKey>,
    /// `C`, for `π_iss`.
    pub request: Option<&'a [u8; 32]>,
    /// The tag and its point, for `π_id`, `π_iss` and `π_att`.
    pub tag: Option<(&'a [u8; TAG_BYTES], &'a [u8; POINT_BYTES])>,
}

/// The label of the coefficients that combine the UOV equations.
const GAMMA_LABEL: &[u8] = b"PCS/UOV-GAMMA";

/// The coefficients `γ` and `P* = Σ γ_e P_e` of the UOV constraint in the field of the level `L`,
/// or nothing.
pub(crate) type Prepared<L> = Option<(Vec<<L as Level>::Field>, Vec<<L as Level>::Field>)>;

fn kind_name(kind: ProofKind) -> &'static [u8] {
    match kind {
        ProofKind::Identifier => b"R_Tag",
        ProofKind::Issuance => b"R_iss",
        ProofKind::Attestation => b"R_att",
        ProofKind::Possession => b"R_Possess",
    }
}

impl Relation<'_> {
    fn offsets(&self) -> Offsets {
        Offsets::of(self.kind, &self.layout)
    }

    /// The bytes of the input of `H_com` (`"PCS/HCOM" ‖ usk ‖ ρ`) as gadget inputs.
    fn hcom_input(rho: usize) -> Vec<Byte> {
        let mut input: Vec<Byte> = H_COM_LABEL.iter().map(|&b| Byte::Public(b)).collect();
        input.extend((0..16).map(|i| Byte::Witness(8 * i)));
        input.extend((0..16).map(|i| Byte::Witness(rho + 8 * i)));
        input
    }

    /// The bytes of the input of `H_tag` (`"PCS/HTAG" ‖ usk ‖ x`).
    fn htag_input(point: &[u8; POINT_BYTES]) -> Vec<Byte> {
        let mut input: Vec<Byte> = H_TAG_LABEL.iter().map(|&b| Byte::Public(b)).collect();
        input.extend((0..16).map(|i| Byte::Witness(8 * i)));
        input.extend(point.iter().map(|&b| Byte::Public(b)));
        input
    }
}

/// `out_i + bit_i(public) = 0` for every output bit.
fn constrain_public<E: Eval>(e: &mut E, out: &[Val<E::L>], public: &[u8]) {
    for (i, v) in out.iter().enumerate() {
        let bit = e.constant_bit((public[i / 8] >> (i % 8)) & 1);
        let c = e.add(*v, bit);
        e.constrain_zero(c);
    }
}

impl Statement for Relation<'_> {
    type Prepared<L: Level> = Prepared<L>;

    fn witness_bits(&self) -> usize {
        self.offsets().bits
    }

    fn degree(&self) -> usize {
        self.layout.degree()
    }

    fn write_public(&self, out: &mut Vec<u8>) {
        let mut item = |data: &[u8]| {
            out.extend_from_slice(&(data.len() as u64).to_le_bytes());
            out.extend_from_slice(data);
        };
        item(b"PCS/UOV-RELATION-V1");
        item(kind_name(self.kind));
        item(&(self.layout.degree() as u64).to_le_bytes());
        item(&(self.layout.committed_states() as u64).to_le_bytes());
        if let Some(hvk) = self.hvk {
            item(hvk.digest());
        }
        if let Some(request) = self.request {
            item(request);
        }
        if let Some((tag, point)) = self.tag {
            item(tag);
            item(point);
        }
    }

    fn prepare<L: Level>(&self, chall2: &Challenge<L>) -> Prepared<L> {
        match (self.kind, self.hvk) {
            (ProofKind::Possession | ProofKind::Attestation, Some(hvk)) => {
                let gamma = chall2.coefficients(GAMMA_LABEL, PARAMS.m());
                let combined = uov::combine(hvk.expanded(), &gamma);
                Some((gamma, combined))
            }
            _ => None,
        }
    }

    fn constraints<L: Level, E: Eval<F = L::Field>>(&self, prepared: &Prepared<L>, e: &mut E) {
        let off = self.offsets();
        if let (Some(rho), Some(hcom)) = (off.rho, off.hcom) {
            let state = keccak::shake256_input(e, &Self::hcom_input(rho));
            let out = keccak::constrain_permutation(e, &self.layout, state, hcom, 256);
            match (self.request, off.c_prime) {
                (Some(request), _) => constrain_public(e, &out, request),
                (None, Some(c_prime)) => {
                    for (i, v) in out.iter().enumerate() {
                        let c = e.add(*v, e.bit(c_prime + i));
                        e.constrain_zero(c);
                    }
                }
                (None, None) => unreachable!("H_com's output is public or committed"),
            }
            // given back to the evaluator, which wipes what the prover's held (`Eval::take_vals`)
            e.give_vals(out);
        }
        if let (Some(c_prime), Some(salt), Some(s), Some(hash)) =
            (off.c_prime, off.salt, off.s, off.hash)
        {
            let mut input: Vec<Byte> = (0..32).map(|i| Byte::Witness(c_prime + 8 * i)).collect();
            input.extend((0..16).map(|i| Byte::Witness(salt + 8 * i)));
            let state = keccak::shake256_input(e, &input);
            let out = keccak::constrain_permutation(e, &self.layout, state, hash, 8 * TARGET_BYTES);
            let mut target = e.take_vals(TARGET_BYTES);
            target.extend(
                out.as_chunks::<8>()
                    .0
                    .iter()
                    .map(|bits| uov::embed_bits(e, bits)),
            );
            e.give_vals(out);
            let (gamma, combined) = prepared.as_ref().expect("prepared for the UOV equation");
            uov::constrain(e, S_BYTES, combined, s, gamma, &target);
            e.give_vals(target);
        }
        if let (Some(htag), Some((tag, point))) = (off.htag, self.tag) {
            let state = keccak::shake256_input(e, &Self::htag_input(point));
            let out = keccak::constrain_permutation(e, &self.layout, state, htag, 8 * TAG_BYTES);
            constrain_public(e, &out, tag);
            e.give_vals(out);
        }
    }
}

/// What a witness is built from.
pub(crate) struct WitnessInput<'a> {
    pub usk: &'a HashTagKey,
    /// `ρ` of the issuance tape (`π_iss`).
    pub tape: Option<&'a [u8; 16]>,
    /// The credential (`π_att`, `π_prove`).
    pub cred: Option<&'a UovCredential>,
    /// The point of the tag (`π_id`, `π_iss`, `π_att`).
    pub point: Option<&'a [u8; POINT_BYTES]>,
}

/// The witness of `kind` under `layout`, in a buffer wiped on drop.
pub(crate) fn witness(
    kind: ProofKind,
    layout: &Layout,
    input: &WitnessInput<'_>,
) -> Secret<Vec<u8>> {
    // `::uov`: the name `uov` is the module of the gadget here
    #[cfg(feature = "constant-time")]
    let _dit = side_channel_toolkit::dit::DitGuard::new();
    let off = Offsets::of(kind, layout);
    let mut w = Secret::new(vec![0u8; off.bits / 8]);
    let usk = input.usk.as_bytes();
    w[..16].copy_from_slice(usk);
    let rho = Secret::new(input.cred.map(|c| c.rho).or(input.tape.copied()));
    let put = |w: &mut [u8], at: usize, bytes: &[u8]| {
        w[at / 8..at / 8 + bytes.len()].copy_from_slice(bytes)
    };
    // the inputs of the hashes and the states of their permutations hold `usk`, `ρ` and the
    // credential: every buffer is wiped on drop, and `write_witness` writes the states into the
    // witness without a copy on the heap and wipes the stack below it. Every input is allocated at
    // its final length, so that no reallocation leaves a copy behind
    if let (Some(at), Some(rho)) = (off.rho, rho.as_ref()) {
        put(&mut w, at, rho);
        let mut hcom_in = Secret::new(Vec::with_capacity(H_COM_LABEL.len() + 32));
        hcom_in.extend_from_slice(H_COM_LABEL);
        hcom_in.extend_from_slice(usk);
        hcom_in.extend_from_slice(rho);
        let block = Secret::new(keccak::shake256_block(&hcom_in));
        layout.write_witness(&block, &mut w, off.hcom.expect("with ρ"));
        if let (Some(cred), Some(salt_at), Some(s_at), Some(c_at), Some(hash_at)) =
            (input.cred, off.salt, off.s, off.c_prime, off.hash)
        {
            let c_prime = Secret::new(h_com(usk, rho));
            put(&mut w, salt_at, &cred.salt);
            put(&mut w, s_at, &cred.s);
            put(&mut w, c_at, &c_prime[..]);
            let mut hash_in = Secret::new(Vec::with_capacity(c_prime.len() + cred.salt.len()));
            hash_in.extend_from_slice(&c_prime[..]);
            hash_in.extend_from_slice(&cred.salt);
            let block = Secret::new(keccak::shake256_block(&hash_in));
            layout.write_witness(&block, &mut w, hash_at);
        }
    }
    if let (Some(at), Some(point)) = (off.htag, input.point) {
        let mut htag_in = Secret::new(Vec::with_capacity(H_TAG_LABEL.len() + 16 + point.len()));
        htag_in.extend_from_slice(H_TAG_LABEL);
        htag_in.extend_from_slice(usk);
        htag_in.extend_from_slice(point);
        let block = Secret::new(keccak::shake256_block(&htag_in));
        layout.write_witness(&block, &mut w, at);
    }
    w
}

#[cfg(test)]
mod tests {
    use rand::{Rng, SeedableRng, rngs::StdRng};
    use voleith::{Gf128, L128, Profile, cs::CheckEval, proof::prove_unchecked, prove, verify};

    use super::*;
    use crate::{
        kiprf::hash::h_tag,
        pcreds::uov::{
            Fast, Small, UovVariant,
            base::{SigmaUov, UovTape},
            rng::Bridge,
        },
    };

    const LAYOUTS: [Layout; 2] = [Layout::DEGREE_2, Layout::DEGREE_16];
    /// The profiles of the variants.
    const PROFILES: [Profile<L128>; 2] = [Small::PROFILE, Fast::PROFILE];

    struct Fixture {
        hvk: UovVerificationKey,
        usk: HashTagKey,
        tape: UovTape,
        request: [u8; 32],
        cred: UovCredential,
        point: [u8; 32],
        tag: [u8; 48],
    }

    fn fixture(seed: u64) -> Fixture {
        let mut rng = StdRng::seed_from_u64(seed);
        let (hvk, sk) = SigmaUov::keygen(&mut rng);
        let usk = HashTagKey::from_bytes(rng.r#gen());
        let tape = UovTape::sample(&mut rng);
        let request = SigmaUov::prepare_issue(&usk, &tape);
        let pre = SigmaUov::blind_issue(&sk, &request, &mut rng).unwrap();
        let cred = SigmaUov::unblind(&hvk, &usk, &pre, &tape).unwrap();
        let point: [u8; 32] = rng.r#gen();
        let tag = h_tag(usk.as_bytes(), &point);
        Fixture {
            hvk,
            request: request.0,
            usk,
            tape,
            cred,
            point,
            tag,
        }
    }

    fn relation<'a>(f: &'a Fixture, kind: ProofKind, layout: Layout) -> Relation<'a> {
        Relation {
            kind,
            layout,
            hvk: (kind != ProofKind::Identifier).then_some(&f.hvk),
            request: (kind == ProofKind::Issuance).then_some(&f.request),
            tag: (kind != ProofKind::Possession).then_some((&f.tag, &f.point)),
        }
    }

    fn witness_of(f: &Fixture, kind: ProofKind, layout: &Layout) -> Secret<Vec<u8>> {
        witness(
            kind,
            layout,
            &WitnessInput {
                usk: &f.usk,
                tape: (kind == ProofKind::Issuance).then_some(f.tape.as_bytes()),
                cred: matches!(kind, ProofKind::Attestation | ProofKind::Possession)
                    .then_some(&f.cred),
                point: (kind != ProofKind::Possession).then_some(&f.point),
            },
        )
    }

    const KINDS: [ProofKind; 4] = [
        ProofKind::Identifier,
        ProofKind::Issuance,
        ProofKind::Attestation,
        ProofKind::Possession,
    ];

    /// The witness bits of the module docs, and every honest witness satisfies its relation.
    #[test]
    fn honest_witnesses_satisfy_the_relations() {
        let f = fixture(1);
        for layout in LAYOUTS {
            let states = layout.committed_bits();
            for (kind, bits) in [
                (ProofKind::Identifier, 128 + states),
                (ProofKind::Issuance, 256 + 2 * states),
                (ProofKind::Possession, 384 + 952 + 256 + 2 * states),
                (ProofKind::Attestation, 384 + 952 + 256 + 3 * states),
            ] {
                let rel = relation(&f, kind, layout);
                assert_eq!(rel.witness_bits(), bits, "{kind:?}");
                let w = witness_of(&f, kind, &layout);
                let chall2 = Challenge::<L128>::from_slice(&[3; 56]).expect("56 bytes at λ = 128");
                let prepared = rel.prepare(&chall2);
                let mut check = CheckEval::<Gf128>::new(&w, rel.degree() as u32);
                rel.constraints::<L128, _>(&prepared, &mut check);
                assert_eq!(
                    check.first_failure(),
                    None,
                    "{kind:?} degree {}",
                    layout.degree()
                );
            }
        }
    }

    /// Real proofs for every relation, layout and profile verify, and are bound to their context.
    #[test]
    fn proofs_verify_and_bind_their_context() {
        let f = fixture(2);
        let mut rng = StdRng::seed_from_u64(3);
        for layout in LAYOUTS {
            for profile in PROFILES {
                for kind in KINDS {
                    let rel = relation(&f, kind, layout);
                    let w = witness_of(&f, kind, &layout);
                    let proof =
                        prove(&profile, &rel, &w, b"ctx", &mut Bridge(&mut rng)).expect("prove");
                    assert_eq!(verify(&profile, &rel, b"ctx", &proof), Ok(()), "{kind:?}");
                    assert!(verify(&profile, &rel, b"other", &proof).is_err());
                }
            }
        }
    }

    /// The malicious inputs (a tag from another key, a credential of another key, another
    /// request): the honest prover refuses, and a cheating prover's proof is rejected.
    #[test]
    fn false_statements_are_rejected() {
        let f = fixture(4);
        let g = fixture(5);
        let mut rng = StdRng::seed_from_u64(6);
        let layout = Layout::DEGREE_16;
        let profile = Fast::PROFILE;
        // an attestation whose tag comes from another key, with f's credential
        let mut rel = relation(&f, ProofKind::Attestation, layout);
        rel.tag = Some((&g.tag, &f.point));
        let w = witness_of(&f, ProofKind::Attestation, &layout);
        assert!(prove(&profile, &rel, &w, b"", &mut Bridge(&mut rng)).is_err());
        let forged = prove_unchecked(&profile, &rel, &w, b"", &mut Bridge(&mut rng)).unwrap();
        assert!(verify(&profile, &rel, b"", &forged).is_err());
        // a possession proof with g's credential and f's key
        let rel = relation(&f, ProofKind::Possession, layout);
        let w = witness(
            ProofKind::Possession,
            &layout,
            &WitnessInput {
                usk: &f.usk,
                tape: None,
                cred: Some(&g.cred),
                point: None,
            },
        );
        assert!(prove(&profile, &rel, &w, b"", &mut Bridge(&mut rng)).is_err());
        let forged = prove_unchecked(&profile, &rel, &w, b"", &mut Bridge(&mut rng)).unwrap();
        assert!(verify(&profile, &rel, b"", &forged).is_err());
        // an issuance proof for another request
        let mut rel = relation(&f, ProofKind::Issuance, layout);
        rel.request = Some(&g.request);
        let w = witness_of(&f, ProofKind::Issuance, &layout);
        assert!(prove(&profile, &rel, &w, b"", &mut Bridge(&mut rng)).is_err());
        let forged = prove_unchecked(&profile, &rel, &w, b"", &mut Bridge(&mut rng)).unwrap();
        assert!(verify(&profile, &rel, b"", &forged).is_err());
        // a proof under another helper key
        let rel = relation(&f, ProofKind::Possession, layout);
        let w = witness_of(&f, ProofKind::Possession, &layout);
        let proof = prove(&profile, &rel, &w, b"", &mut Bridge(&mut rng)).unwrap();
        let other = Relation {
            hvk: Some(&g.hvk),
            ..relation(&f, ProofKind::Possession, layout)
        };
        assert!(verify(&profile, &other, b"", &proof).is_err());
    }
}
