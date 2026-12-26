# Predicate Credentials (PCreds)

[![Rust](https://img.shields.io/badge/rust-1.95.0%2B-blue.svg?maxAge=3600)](https://github.com/etairi/predicate-credential-system)

Rust implementation of the *predicate credentials* (PCreds) of the accompanying paper. In the
words of its §4: "A predicate credential system (PCreds) lets users obtain a credential from a
helper once enough credentialed users satisfying some policy attest for them, and then prove
anonymously that they are credentialed or that a message comes from a credentialed user." Users
reach attesters through contact names, an attestation is addressed to the requester's
identifier, and for the threshold policy the helper issues once the attestations come from `k`
distinct credentialed users, without learning who they are. The pairing-based instantiations run
on BLS12-381 with [`bls12_381_plus`](https://crates.io/crates/bls12_381_plus), a fork of zkcrypto's
`bls12_381` whose arithmetic is constant time.

> **Research artifact.** Not audited. See [Security notes and limitations](#security-notes-and-limitations).

The module `pcreds` implements the protocol `Π_PCreds` (§4.2) of the ideal functionality
`F_PCreds` (§4.1), generic over its building blocks, with the pairing-based instantiations of §5
and the post-quantum instantiations of §5.2.3 (feature `lattice`) and §5.2.4 (feature `uov`; see
[Instantiations](#instantiations)). The standalone [Jali library](https://github.com/etairi/jali)
implements the lattice zero-knowledge proofs that the lattice instantiation uses (the LNP22 proof
stack described in the [Rust port plan](./docs/lnp22-rust-port-plan.md)); this crate depends on
its crates.io release (feature `jali`). See Jali's README for its status and limits. The UOV
instantiation's signature scheme, UOV in the version of round 3 of NIST's call for additional
digital signature schemes, and its proof system are the crates
[quadric-uov](https://crates.io/crates/quadric-uov) and [voleith](https://crates.io/crates/voleith).

## Overview

A user `P` holds a tag key `usk_P` and, with a helper key `hvk`, the identifier
`id_P = Tag(usk_P, x_0)` at the identifier point `x_0 = H_id(⟨hvk⟩)` of that key. An attestation
from `P` to `Q` carries an *attestation tag* at the *recipient point* `x_Q`, where `j_Q` is the
least counter with `x_Q ≠ x_0` (§4.2, "Identifiers and attestation tags"):

```math
x_0 = H_{\mathsf{id}}(\langle hvk \rangle), \qquad id_P = \mathsf{Tag}(usk_P, x_0), \qquad x_Q = H_{\mathsf{req}}(\langle pp, hvk, id_Q, j_Q \rangle), \qquad t_{P \to Q} = \mathsf{Tag}(usk_P, x_Q)
```

Each helper key determines its own identifier point, so a user who reuses `usk_P` with two
helpers has unrelated identifiers at them.

One key gives the same tag at a given recipient, so repeated attestations from one source count
once, through whatever contact names they arrive; tags at different recipients are unlinkable.
The helper keeps the set `I` of identifiers it has issued to and issues at most once per
identifier. What each party learns (§4.1, Table "What each party learns"): the attester learns
`id_Q` and the contact name through which it was reached; the recipient learns the tag; the
helper learns `id_Q`, the tags named in the request and the policy result; a membership proof on
a message reveals nothing about the prover.

### Interfaces, protocol steps and methods

`pcreds::Protocol<Bk>` holds `pp` and implements every step of the protocol box; the calls of
`F_PCreds` that keep state between messages are values the caller holds (`PendingAttestation`,
the `Attestation`s, `IssuanceState`, `EvaluatedRequest`), and the algorithm that completes a
call takes its pending state by value ("pending state is consumed on completion"). Delivery,
contact routing and the bulletin board are the application's.

| `F_PCreds` (§4.1) | `Π_PCreds` (§4.2) | `pcreds::Protocol` |
|---|---|---|
| (setup, helper) | `pp = (pp_Σ, H_id, H_req, H_1)`; `(hvk, sk) ← KeyGen(pp)`, `I ← ∅`; users return `⊥` if `hvk ∉ V_pp`; all parties derive `x_0 = H_id(⟨hvk⟩)` | `setup(label)`, `from_public_parameters(pp)`; `helper_keygen(policy, rng)`, `helper_keygen_with_store`, `restore_helper`, `helper_from_key_pair`; users: `helper_key(vk)`, once (the `HelperKey` carries `x_0`) |
| `Register` | reuse `usk` or sample `usk ← TagKeyGen(1^λ)`; `id = Tag(usk, x_0)`, `RegisterFailed` if `⊥` | `register(&hvk, rng)`, `register_reusing(&hvk, &user)`; `user(&hvk, usk)`, `check_user(&hvk, &user)` for a stored key |
| `ContactRegister` | register a route with the contact service | none (the application's contact service) |
| `AttestationRequest` | `Q`: `π_id` for `R_Tag` at `(id_Q, x_0)` under `(ssid, P̃)`; `P`: checks `id_Q ∈ T` and `π_id`, retains the request | `request_attestation(&hvk, &user, ssid, contact, rng)`; `receive_attestation_request(&hvk, &request, ssid, contact)` → `PendingAttestation` |
| `AttestationRequestResponse` | `P`: `t_{P→Q}`, `σ* = ReRand(…)`, `π_att`; `Q`: checks `t ∈ T` and `π_att`, keeps the first attestation per tag | `attest(&hvk, &attester, &cred, pending, rng)`; `check_attestation(&hvk, id_q, &att)` / `verify_attestation` |
| `CredentialRequest` | `Q`: `Ĉ = PrepareIssue(hvk, usk_Q; τ)`, `CredentialRequestFailed` if `Ĉ = ⊥`, `π_iss` under `(ssid, att⃗)`; helper: checks `id_Q ∈ T` and `π_iss`, computes `N''` and `v = [\|N''\| ≥ k]` | `request_credential(&hvk, &user, attestations, ssid, rng)` → `(CredentialRequest, IssuanceState)`; `evaluate_request(&helper, &message, ssid)` → `EvaluatedRequest` (`id()`, `tags()` = `N''`, `is_valid()` = `v`) |
| `CredentialRequestResponse` | helper, on `d ∈ {policy, root}`: `Fail`, `issued`, or `I ← I ∪ {id_Q}` and then `σ̂ ← BlindIssue(sk, Ĉ)`; `Q`: `Unblind`, `Verify` | `respond(&mut helper, evaluated, Decision::Policy / Decision::Root, rng)` → `Reply::{Fail, Issued, PreCredential(σ̂)}`; `unblind(&hvk, &user, &pre, state)` → `Credential` |
| `Prove` | `σ* = ReRand(…)`, `π_prove` for `R_Possess` under `m` | `prove(&hvk, &user, &cred, m, rng)` → `MembershipProof` |
| `Verify` | the check of `π_prove` under `m` | `verify(&hvk, m, &proof)`; `check_membership` names the reason of a rejection |

The proof contexts, `H_id` and `H_req` are public functions of public data
(`identifier_context`, `attestation_context`, `issuance_context`, `prove_context`,
`identifier_point`, `recipient_point`), so that a test harness can play a cheating prover; every
verifier rebuilds its context itself.

**Application contexts (OpenVTC, not in the paper).** `attest_in_context`,
`check_attestation_in_context` and `verify_attestation_in_context` bind an attestation to the
caller's bytes `app`, such as a validity window or the deployment's statement metadata, and
`request_credential_in_context` and `evaluate_request_in_context` bind `π_iss` to the context of
each attestation and to the request's own one. The attester, the requester and the helper supply
the same bytes, and a verifier takes them from its own copy of the public data, never from the
prover. An attestation then verifies under its own context only and counts for the helper only
under it, while its tag, and so the count of distinct attesters, does not depend on it. Without
application contexts every context is the paper's, byte for byte ([Design
notes](./docs/design-notes.md#contexts)). The lattice backend gets them too, as its proofs take
the same contexts.

## Instantiations

`Π_PCreds` starts from "a credential base `Σ` that certifies a user's secret tag key `usk`", with
a key-injective PRF `Tag` and a NIZK (§4.2). In code, one such
triple is a
`pcreds::Backend`, and `Protocol<Bk>` is written once over it.

| Backend | Credential base | Tag | NIZK | Status |
|---|---|---|---|---|
| `pcreds::pairing::PairingBackend<E, B, T>` | `B = PS` (`Σ-PS`, §5.2.1) or `BBS<H>` (`Σ-BBS`, §5.2.2) | `T = kiprf::DDH<G1, H>` (`Tag_DDH`, §5.1.1) or `kiprf::DY<G1, H>` (`Tag_DY`, §5.1.2) | generalized Schnorr proofs after the IETF CFRG drafts `draft-irtf-cfrg-sigma-protocols-04` and `draft-irtf-cfrg-fiat-shamir-04` | implemented, every pair, over BLS12-381 (`H = hash::bls12_381::G1Hasher`) |
| `pcreds::lattice::LatticeBackend` | `Σ-vSIS` (§5.2.3) on an NTRU trapdoor | short-key `Tag_LWR` (§5.1.3) | Jali proofs (LNP22) with Katsumata's transform | implemented (feature `lattice`) |
| `pcreds::uov::UovBackend<V>` | `Σ-UOV` (§5.2.4), a UOV signature (uov-Ip, round 3) on a hash commitment | `Tag_Hash` (§5.1.4), SHAKE256 | VOLE-in-the-head proofs (FAEST v2 building blocks, crate `voleith`), constraints of degree 16 (`V = Small`, `Fast`) or 2 (`SmallDegree2`, `FastDegree2`) | implemented (feature `uov`, on by default, crates quadric-uov and voleith) |

`pcreds::pairing::PairingProtocol<E, B, T>` is `Protocol<PairingBackend<E, B, T>>`. The paper's
main instantiation is `Σ-PS` with `Tag_DDH`, i.e.
`PairingProtocol<Bls12_381, PS, DDH<G1Projective, G1Hasher>>` (the [example](#example) below).
`Σ-EQ` and `Σ-MAC`, which the earlier construction supported, were dropped: the current paper does
not have them. Not part of the paper either: `pcreds::pairing::ietf` derives the generators of
`Σ-BBS` as IETF BBS (BLS12-381-SHA-256) does, so that a credential is an IETF BBS signature on
`(usk, ρ)`, with byte bridges to IETF keys and signatures; presentations are not IETF BBS proofs
([Encodings](./docs/encodings.md#interoperability-with-ietf-bbs-pcredspairingietf)).

### Sizes

Bytes over BLS12-381 (`G_1` 48, `G_2` 96, `Z_p` 32, compressed) at `k = 5`, in the fixed-format
encoding of `pcreds::codec`, for either tag. `tests/pcreds.rs` (`sizes_match_the_paper`) asserts
every number, for all four base/tag pairs; they agree with the paper's Table "Sizes" (§6).

| Base | `att` | `π` (`k = 5`) | `cred` | membership proof |
|------|-------|---------------|--------|------------------|
| `Σ-PS` | 240 | 1344 | 96 | 192 |
| `Σ-BBS` | 448 | 2384 | 112 | 400 |

* `att` = `t` (48) + `σ*` + `π_att`: for `Σ-PS` `(σ'_1, σ'_2)` (96) and `(c, z_usk, z_t)` (96);
  for `Σ-BBS` `(Ā, B̄, D)` (144) and `c` with seven responses (256).
* `π` (`CredentialRequest::size`) counts, as in the paper, the `k` attestations, the issuance
  request `Ĉ` (48) and the requester's issuance proof `π_iss = (c, z_usk, z_ρ)` (96). The wire
  encoding of a credential request (`to_compact_bytes`) adds `id_Q` (48) and a 4-byte count:
  1396 and 2436 bytes.
* `cred` is the credential of the base: `(σ_1, σ_2)` for `Σ-PS`, `(A, e, ρ)` for `Σ-BBS`.
* A membership proof is `σ*` and `π_prove`. An identifier `id` has 48 bytes.

Layouts, the derived canonical encodings and the JSON forms: [Encodings](./docs/encodings.md).

### The lattice instantiation (feature `lattice`)

`pcreds::lattice::LatticeProtocol` is `Protocol<LatticeBackend>`: the same protocol over the
credential base `Σ-vSIS` on an NTRU trapdoor (the crate `ntru-trapdoor`), the short-key LWR tag
(`kiprf::LWR`) and Jali proofs for the four relations `R_Tag`, `R_att`, `R_iss` and `R_Possess`.
Every proof is a Jali proof with Katsumata's transform, of 170 to 504 kilobytes, that takes
under a second to prove or to verify at one thread, with up to about 0.25 GB of memory. A credential is `(s, x_1, x_0)`,
6144 bytes, and a show is empty (lattice signatures do not re-randomize: the whole credential is
the witness). The sizes, measured on real proofs (`tests/lattice_sizes.rs`), are exact, since
every proof of a Jali parameter set has one length (`lattice::sets`), and the decoders and
verifiers bound each proof at twice that length:

| object | bytes | proof bound |
|---|---|---|
| attestation request `id_Q ‖ π_id` | 170,316 | `π_id` ≤ 339,952 |
| `att` = `t ‖ π_att` | 504,620 | `π_att` ≤ 1,008,560 |
| `π` at `k = 5` (five attestations, `Ĉ`, `π_iss`) | 2,851,768 | `π_iss` ≤ 652,208 |
| credential request at `k = 5` on the wire | 2,852,108 | |
| reply with `σ̂ = (s, x_1)` | 5377 | |
| membership proof `π_prove` | 471,404 | `π_prove` ≤ 942,800 |

An identifier has 336 bytes and `hvk` 2560, the helper's stored key 8489 (with its issuance
count). Measured on 2026-11-25 with Jali 0.3.4: [Testing and
benchmarks](./docs/testing-and-benchmarks.md#measurements-of-the-lattice-instantiation).

The parameters follow the paper's base lemma: the issuance randomness `x_0` has 3 ternary
components, which make the request pseudorandom under MLWE (lem:base-vsis (b); lattice-estimator
prices the instance at 2^344.9 in rough mode, `tools/lattice/hiding_estimate.sage`), and the
proofs bound `s` on both sides, `1 ≤ ‖s‖² ≤ β_s²`, so that they extract `s ≠ 0` (Jali's
`Norm::L2SquaredRange`); §5.2.3 of the paper gives the argument. The four Jali parameter sets were derived for
this backend with Jali's parameter tool (`tools/lattice/sets/`).

Running times at one thread / with the feature `parallel` on ten
cores (`cargo bench --bench lattice`, Apple M4, rustc 1.100.0, Jali 0.3.4,
2026-11-25, criterion's means): an attestation takes 589 ms / 323 ms to make and 242 ms / 213 ms
to check, the helper's evaluation of a request at `k = 5` 1.29 s / 385 ms, a credential request
(`π_iss`) 237 to 326 ms / 161 to 165 ms (at `k = 1, 3, 5`), a membership proof 434 ms / 260 ms
and its check 186 ms / 161 ms, and `π_id` 183 ms / 96 ms with its check 49 ms / 47 ms. The
provers vary with the restarts of their rejection sampling, by up to ±43 % at one thread.
`respond` (`BlindIssue` and the record) takes 0.26 ms, `Unblind` 0.10 ms, `KeyGen` 5.7 ms and
`Setup` 0.36 ms. The benchmark process with `parallel` peaked at 0.92 GB. With Jali 0.5.0, after
0.2.0, the same proofs take 0.59 to 0.76 of the time and their checks 0.65 to 0.81, on one core of
an AMD EPYC with AVX2 (2026-12-26). Details: [Testing and
benchmarks](./docs/testing-and-benchmarks.md#measurements-of-the-lattice-instantiation).

### The UOV instantiation (feature `uov`)

`pcreds::uov::UovProtocol<V>` is `Protocol<UovBackend<V>>`: the same protocol over the credential
base `Σ-UOV`, in which the helper signs `C = H_com(usk ‖ ρ)` with UOV (uov-Ip of the round-3
specification, crate quadric-uov), the tag `Tag_Hash(usk, x) = H_tag(usk ‖ x)` with SHAKE256, and
VOLE-in-the-head proofs of the four relations (crate `voleith`), which evaluate SHAKE256 and the
UOV verification equation over one committed witness. The two crates live in their own
repositories (votura-io/quadric and votura-io/voleith), with their own tests and benchmarks. A
credential is `(s, salt, ρ)`, 151 bytes, `hvk` 46,591 bytes, an identifier 48, and a show is empty.
Every proof of a kind has one length. At `k = 5`, in the variants `Small` and `Fast` (the VOLE
parameters of FAEST-128s and FAEST-128f in version 2 of FAEST):

| object | `Small` | `Fast` |
|---|---|---|
| attestation request `id ‖ π_id` | 14,058 | 19,796 |
| `att` = `t ‖ π_att` | 33,671 | 48,324 |
| `π` at `k = 5` | 191,373 | 274,456 |
| membership proof `π_prove` | 24,823 | 35,476 |

Running times (`cargo bench --bench uov`, this crate's default features, Apple M4, one thread, rustc
1.101.0, 2026-12-26, the least of three runs), `Small` / `Fast`: an attestation takes 13.5 / 7.84
ms to make and 7.34 / 1.80 ms to check, the helper's evaluation of a request at `k = 5` 42.2 / 10.2
ms, a credential request 9.19 / 5.11 ms, a membership proof 10.3 / 5.49 ms and its check 5.59 /
1.32 ms. `BlindIssue` takes 15.4 µs and `Unblind` 9.0 µs. With the releases of quadric-uov and
voleith in 0.2.0 the proofs took 1.4 to 2.0 times as long and the checks 1.7 to 2.3 times. The
variants at degree 2 have proofs 3.8 to 4.7 times longer and are slower in every check. Their
provers take about twice as long in `Small` and about the same time in `Fast`. The timing screening
covers an Apple M4 and an AMD EPYC: [design notes](./docs/design-notes.md#the-uov-instantiation-feature-uov), [constant
time](./docs/constant-time.md), [measurements](./docs/testing-and-benchmarks.md#measurements-of-the-uov-instantiation).

## Example

Two founders are admitted by the helper as root users and attest for Carol, who obtains a
credential under the threshold policy `Pol_2` and then proves membership on a message. The
example is compiled and run by `cargo test --doc` (the crate includes this README as a doctest).

```rust
use predicate_credential_system::{
    curve::{Bls12_381, G1Projective},
    Error,
    hash::bls12_381::G1Hasher,
    kiprf::DDH,
    pcreds::{
        CredentialRequest, Decision, Policy, Protocol, Reply,
        pairing::{PS, PairingBackend},
    },
};
use rand::{SeedableRng, rngs::StdRng};

/// `Σ-PS` with `Tag_DDH` over BLS12-381, the paper's main instantiation.
type Bk = PairingBackend<Bls12_381, PS, DDH<G1Projective, G1Hasher>>;

fn main() -> Result<(), Error> {
    // Seeded so that the example is reproducible. A deployment draws every key and every
    // proof from the operating system's CSPRNG (`rand::rngs::OsRng`).
    let mut rng = StdRng::seed_from_u64(2026);

    // The helper: transparent setup from the deployment label, and its key under Pol_2.
    let issuer = Protocol::<Bk>::setup(b"example.org/community")?;
    let mut helper = issuer.helper_keygen(Policy::threshold(2)?, &mut rng);

    // Users accept the published pp only if Setup derives it from its label, and check the
    // published hvk once (hvk ∈ V_pp).
    let pcreds = Protocol::<Bk>::from_public_parameters(issuer.public_parameters().clone())?;
    let hvk = pcreds.helper_key(helper.key().vk())?;

    // Root users: ordinary requests without attestations, which the policy rejects and the
    // helper admits with d = root, after ITS OWN admission check.
    let mut members = Vec::new();
    for ssid in [b"root-alice".as_slice(), b"root-bob"] {
        let user = pcreds.register(&hvk, &mut rng)?;
        let (request, state) = pcreds.request_credential(&hvk, &user, Vec::new(), ssid, &mut rng)?;
        let evaluated = issuer.evaluate_request(&helper, &request, ssid)?;
        assert!(!evaluated.is_valid());
        let Reply::PreCredential(pre) =
            issuer.respond(&mut helper, evaluated, Decision::Root, &mut rng)?
        else {
            unreachable!("a root admission of a new identifier issues");
        };
        let cred = pcreds.unblind(&hvk, &user, &pre, state)?;
        members.push((user, cred));
    }

    // Carol asks each member for an attestation through the member's contact name. She proves
    // that she owns her identifier (π_id); a member attests only on a checked request.
    let carol = pcreds.register(&hvk, &mut rng)?;
    let mut attestations = Vec::new();
    for (j, (member, cred)) in members.iter().enumerate() {
        let (ssid, contact) = (format!("att-{j}"), format!("member-{j}@example.org"));
        let (ssid, contact) = (ssid.as_bytes(), contact.as_bytes());
        let request = pcreds.request_attestation(&hvk, &carol, ssid, contact, &mut rng)?;
        // the member, on a request that reached it through ITS contact name
        let pending = pcreds.receive_attestation_request(&hvk, &request, ssid, contact)?;
        let att = pcreds.attest(&hvk, member, cred, pending, &mut rng)?;
        // Carol checks the reply before she stores it
        pcreds.check_attestation(&hvk, carol.id(), &att)?;
        attestations.push(att);
    }

    // A second attestation from the first member, through another contact name, carries the
    // same tag: a source counts once, and two attestations from it do not satisfy Pol_2.
    let request =
        pcreds.request_attestation(&hvk, &carol, b"att-2", b"alice@example.net", &mut rng)?;
    let pending =
        pcreds.receive_attestation_request(&hvk, &request, b"att-2", b"alice@example.net")?;
    let again = pcreds.attest(&hvk, &members[0].0, &members[0].1, pending, &mut rng)?;
    assert_eq!(again.tag, attestations[0].tag);
    let twice = vec![attestations[0].clone(), again];
    let (request, _) = pcreds.request_credential(&hvk, &carol, twice, b"req-1", &mut rng)?;
    let evaluated = issuer.evaluate_request(&helper, &request, b"req-1")?;
    assert_eq!(evaluated.tags().len(), 1);
    assert_eq!(issuer.respond(&mut helper, evaluated, Decision::Policy, &mut rng)?, Reply::Fail);

    // Two distinct members: the helper learns id_Q, the tags and the policy result, and
    // issues blindly; Carol's unblind verifies the credential (it fails closed).
    let (request, state) =
        pcreds.request_credential(&hvk, &carol, attestations, b"req-2", &mut rng)?;
    let evaluated = issuer.evaluate_request(&helper, &request, b"req-2")?;
    assert_eq!(evaluated.id(), carol.id());
    assert_eq!(evaluated.tags().len(), 2);
    assert!(evaluated.is_valid());
    let Reply::PreCredential(pre) =
        issuer.respond(&mut helper, evaluated, Decision::Policy, &mut rng)?
    else {
        unreachable!("a valid request of a new identifier issues");
    };
    let cred = pcreds.unblind(&hvk, &carol, &pre, state)?;

    // At most one credential per identifier: a later valid request is answered `issued`.
    let atts = request.attestations.clone();
    let (later, _) = pcreds.request_credential(&hvk, &carol, atts, b"req-3", &mut rng)?;
    let evaluated = issuer.evaluate_request(&helper, &later, b"req-3")?;
    assert_eq!(issuer.respond(&mut helper, evaluated, Decision::Policy, &mut rng)?, Reply::Issued);
    assert_eq!(helper.store().len(), 3); // the set I: two founders and Carol

    // Anonymous use: a membership proof on a message, which anyone holding hvk verifies.
    let proof = pcreds.prove(&hvk, &carol, &cred, b"posted by a member", &mut rng)?;
    assert!(pcreds.verify(&hvk, b"posted by a member", &proof));
    assert!(!pcreds.verify(&hvk, b"another message", &proof));

    // On the wire: the fixed-format encoding, whose sizes are those of the table above.
    assert_eq!(request.attestations[0].size(), 240);
    assert_eq!(request.size(), 2 * 240 + 48 + 96); // k attestations, Ĉ and π_iss
    assert_eq!(proof.size(), 192);
    let bytes = request.to_compact_bytes()?;
    assert_eq!(bytes.len(), 48 + 4 + request.size()); // id_Q and the count
    assert_eq!(CredentialRequest::<Bk>::from_compact_bytes(&bytes)?, request);
    Ok(())
}
```

The same flow runs for `PS` or `BBS<G1Hasher>` with `DDH<G1Projective, G1Hasher>` or
`DY<G1Projective, G1Hasher>` (`tests/pcreds.rs` runs all four). What an operator of a helper
has to decide around these calls (the policy, root admissions, the durability of `I`, the key):
[Operating a helper](./docs/operating-a-helper.md). How an application maps them to its
messages and storage: [OpenVTC integration](./docs/openvtc-integration.md).

## Modules

| Module | Description |
|--------|-------------|
| `pcreds` | The protocol `Π_PCreds` (§4): `Protocol<Bk>` over a `Backend`; its objects and messages (`pcreds::types`: `Policy`, `Helper`, `HelperKey`, `IssuanceStore`, `IssuanceRecord`, `User`, `Credential`, `IssuanceState`, `AttestationRequest`, `Attestation`, `CredentialRequest`, `EvaluatedRequest`, `Decision`, `Reply`, `MembershipProof`); the fixed-format codec (`pcreds::codec`). |
| `pcreds::pairing` | The pairing-based backend `PairingBackend<E, B, T>`, the public relation builders of `R_Tag`, `R_att`, `R_iss`, `R_Possess`, and the credential bases `PS` and `BBS<H>` behind the trait `Base` (`pcreds::pairing::base`). `pcreds::pairing::ietf`: the generators of `Σ-BBS` as IETF BBS (BLS12-381-SHA-256) derives them, under which a credential is an IETF BBS signature, and the byte bridges (not part of the paper). |
| `kiprf` | Key-injective PRFs, the tags (§3.1, §5.1): `DDH` (`Tag_DDH`) and `DY` (`Tag_DY`) behind `ProtocolTag`, with a stand-alone proof of `R_Tag`; with `lattice`, `LWR` (short-key `Tag_LWR`), and with `uov`, `TagHash` (`Tag_Hash`, SHAKE256). |
| `sigma` | Sigma protocols (§2.3): linear relations over `G_1`, `G_2`, `G_T` with shared witness variables, the interactive protocol with simulator and extractor, and the Fiat–Shamir transform with compact `(c, z)` proofs. The transform follows `draft-irtf-cfrg-sigma-protocols-04` (SHAKE128 duplex sponge, compact NARG strings, the context in the tag): relations over `G_1` are the draft's, under its ciphersuite `sigma-proofs_Shake128_BLS12381`, and relations with `G_2` or `G_T` equations use a documented extension of this crate with its own identifier. `tests/ietf_vectors.rs` runs the drafts' vectors (`kat/ietf/`). |
| `hash` | The transcript and the oracles (`H_2 = htag`, the generators of `Σ-BBS` and `Tag_DY`, with `H_id` and `H_req` transcripts of `pcreds`), `hash::duplex_sponge`, the SHAKE128 duplex sponge of `draft-irtf-cfrg-fiat-shamir-04` behind `H_1`, and hash-to-curve for BLS12-381. `hash::testing` (feature `test-utils`): an INSECURE oracle for other groups. |
| `serialization` | Validated compressed byte encoding; with `serde`, JSON forms (multibase base58btc strings). |
| `error` | The error type `Error`: every `⊥` of the paper is a variant. |
| `pcreds::lattice` | Feature `lattice`: the lattice backend `LatticeBackend` (`LatticeProtocol`), its parameters, points and proofs, and the credential base `Σ-vSIS` (`pcreds::lattice::base`). |
| `lattice` | Feature `lattice`: the foundations of the post-quantum instantiation: the parameter set, the ring types `Rq` and `Ternary`, the oracles `H_mat`, `H_id`, `H_req` (`lattice::oracles`) and the embedded Jali parameter sets (`lattice::sets`). |
| `pcreds::uov` | Feature `uov`: the UOV backend `UovBackend<V>` (`UovProtocol<V>`) in the variants `Small`, `Fast`, `SmallDegree2` and `FastDegree2`, its parameters, points and proofs, the credential base `Σ-UOV` (`pcreds::uov::base`) and the four relations as statements of `voleith`. The UOV signature scheme and the proof system are the crates quadric-uov (imported as `uov`) and voleith. |

`Error` is re-exported at the crate root, and Jali as `predicate_credential_system::jali` with the
feature `jali`.

## Feature flags

| Flag | Default | Description |
|------|---------|-------------|
| `serde` | no | `Serialize` / `Deserialize` for the protocol objects: messages as camelCase JSON objects whose leaves are multibase base58btc strings, everything else one string; secrets through a wiping adapter. See [Encodings](./docs/encodings.md). |
| `parallel` | no | rayon-based parallelism inside Jali's prover and verifier and in `ntru-trapdoor`, and across the attestations of a credential request in `Protocol::evaluate_request` (the same verdicts, in batches no wider than the rayon pool, which bounds the memory of a lattice request: up to about 0.25 GB per attestation verification). With the feature `constant-time`, the lattice proofs run in a pool whose threads keep Arm's DIT set (side-channel-toolkit's `dit::pool`). |
| `simd` | yes | The vector kernels of Jali (AVX2, AVX-512, BMI1 and BMI2 on x86-64, NEON on AArch64) and `ntru-trapdoor` (AVX2 and AVX-512 on x86-64, NEON and the SHA3 extension on AArch64), chosen at run time when the processor has the instructions, with the portable code everywhere else. They return the outputs of the portable code, so that nothing a party sends depends on its processor. |
| `print-trace` | no | Nested timings from `ark_std` (the lattice instantiation). |
| `test-utils` | no | Test helpers: the INSECURE hash-to-group oracle `hash::testing` (known discrete logarithms). Never enable in a deployment. |
| `jali` | no | Re-exports [Jali](https://github.com/etairi/jali) as `predicate_credential_system::jali`, the proof backend of the lattice instantiation. |
| `lattice` | no | The post-quantum instantiation: the modules `lattice` and `pcreds::lattice` (`LatticeBackend`, `Σ-vSIS`), and `kiprf::LWR`. Its proofs use Katsumata's transform (Jali's extractable mode) by default, with the embedded extraction sets, which gives the straight-line extraction that the protocol needs. Enables `jali` (with Jali's `serde`, which loads the embedded parameter sets) and `ntru-trapdoor`. Jali and `ntru-trapdoor` come from crates.io, pinned to one release each (Jali `=0.5.0`, `ntru-trapdoor` `=0.2.2`). |
| `lattice-plain` | no | Lattice proofs without Katsumata's transform, several times shorter, which lack the straight-line extraction that the protocol needs: for measurements, not for deployments. It changes the lattice proofs and the digest of the lattice `pp`, so every party of a deployment builds with the same choice, and the two builds refuse each other's parameters and proofs. Enables `lattice`. `lattice-extractable` overrides it. |
| `lattice-extractable` | no | The proofs with Katsumata's transform that `lattice` makes by default, kept for the commands of earlier versions. Overrides `lattice-plain`, so a build with every feature uses the transform. Enables `lattice`. |
| `uov` | yes | The UOV instantiation: the module `pcreds::uov` (`UovBackend`, `Σ-UOV`) and `kiprf::TagHash`, on the crates quadric-uov (UOV signatures, round 3) and voleith (VOLE-in-the-head proofs on the FAEST v2 building blocks), from crates.io and pinned to one release each (quadric-uov `=0.3.0`, voleith `=0.5.0`). |
| `constant-time` | yes | On by default ([constant time](#constant-time)). The constant-time measures that cost time. In the pairing instantiation, the crate's regular Straus method for the products and sums with secret scalars, with Arm's DIT set around them and the pairings (off, the library's variable-time multiplications, which leave copies of the scalars on the heap). In the lattice instantiation, Arm's DIT around `Σ-vSIS`, `Tag_LWR` and every Jali proof (about 1 to 3 % of a proof on the M4, and with `parallel` the proof's threads too), and the features of the same name of Jali and `ntru-trapdoor` (about twice the time of Jali's sampler and of `SampPre` at the PCS set). In the UOV instantiation, Arm's DIT around its computations on secrets, the masked pivot search of its Gaussian elimination, the comparison of its secret keys without an early exit, and the products of GF(2⁸) without lookup tables on targets with neither NEON nor SSSE3 (off, signing takes 16 to 24 % less time). Without it the computations on secrets may run in variable time and the crate claims nothing about timing attacks. See [Constant-time behaviour](./docs/constant-time.md#the-features-constant-time-and-zeroize). |
| `zeroize` | yes | The wiping that happens by itself: the secrets and temporaries of every instantiation on drop, the stack after UOV key generation, signing and proving, and the SHAKE sponges. Explicit calls of `zeroize` and the `Zeroizing` buffers that the API returns (the encodings of secrets) wipe either way. Forwarded to the features of the same name of Jali, `ntru-trapdoor`, quadric-uov, voleith and side-channel-toolkit. |

The crate's dev-dependency on itself enables `test-utils`, `serde`, `jali`, `lattice` and `uov`,
so `cargo test` compiles everything, while a normal build contains, of these, `uov` alone, a
default with `constant-time`, `zeroize` and `simd`. `cargo test` runs the suite in the default build, and
`cargo test --features lattice-plain` with the shorter lattice proofs of that feature. The dev-dependency does not enable the
default features itself, so that `cargo test --no-default-features --features uov,test-utils`
tests the UOV instantiation with the three features off, and the same holds for the other
instantiations.

### Constant time

The feature `constant-time` is on by default. It turns on the constant-time measures that cost
time, in this crate and in Jali, `ntru-trapdoor`, quadric-uov and voleith. On an Apple M4 it cost
5 % to 23 % in the pairing-based provers, 27 % in UOV's `BlindIssue` and at most 4 % in the other
UOV operations, and 22 % to 85 % in the lattice proofs, with the releases in 0.2.0. With those
pinned now, on an AMD EPYC, it costs at most 7 % in the pairing-based functions, 9 % to 18 % in
UOV's `BlindIssue` and 31 % to 63 % in the lattice proofs ([the
measurements](./docs/testing-and-benchmarks.md#the-cost-of-the-feature-constant-time-against-the-papers-table-2026-11-30)).
Turn it off only where nobody who must not learn a secret can measure how long an operation
takes, with `default-features = false, features = ["zeroize", "simd", "uov"]` where the crate is a
dependency. Without it every instantiation computes the same outputs, and the computations on
secrets may run in variable time: the crate then claims nothing about timing attacks, and what
remains is the security of the paper's proofs and, with `zeroize`, the wiping of secrets. What
the feature covers and how it was checked is in the [constant-time notes](./docs/constant-time.md).

## Building and testing

Rust 1.95.0 or higher (edition 2024). The crate is on
[crates.io](https://crates.io/crates/predicate-credential-system), released from this repository
by release-plz ([RELEASING.md](./RELEASING.md)).

```bash
cargo build
cargo test                         # unit, integration and documentation tests
cargo test --doc --all-features    # the documentation tests, this README included
cargo test --test ietf_vectors     # the test vectors of the IETF CFRG drafts (kat/ietf/)
cargo bench --bench pcreds         # Π_PCreds at k = 5 for every pairing-based base/tag pair
cargo bench --bench kiprf          # Tag_DDH and Tag_DY
cargo bench --bench lattice --features lattice   # the lattice instantiation; about 4 minutes at one thread
cargo bench --bench uov --features uov           # the UOV instantiation, four variants; about 6 minutes
```

Each benchmark first prints the sizes of the objects it handles. For stable numbers pin
`cargo bench --bench pcreds` to one core (on Linux `taskset -c N`) and record `rustc --version`
and the commit. What each suite and each benchmark covers:
[Testing and benchmarks](./docs/testing-and-benchmarks.md).

`cargo test` also runs the light tests of the lattice instantiation. Its end-to-end flows and
attacks run many Jali proofs, of up to about a second and 0.25 GB each, so they run in release, one at a
time:

```bash
cargo test --release --features lattice --test lattice_protocol   # the k = 1 flow, about a minute
cargo test --release --features lattice --lib pcreds::lattice      # the relations with real proofs
RUST_TEST_THREADS=1 cargo test --release --features lattice \
    --test lattice_protocol --test lattice_flows --test lattice_adversarial \
    --test lattice_attacks --test lattice_sizes -- --include-ignored --nocapture   # flows, attacks, sizes
cargo test --release --features lattice --test pcreds_correctness lattice  # the generic tests
RUST_TEST_THREADS=1 cargo test --release --features lattice,parallel \
    --test lattice_parallel -- --include-ignored   # attestations in parallel; run it without, too
```

The same commands with `--features lattice-plain` in place of `--features lattice` run them with
the shorter proofs of that feature.

### Continuous integration

`.github/workflows/ci.yml` runs on Ubuntu for every pull request and every push to `main`, and
the DCO check on pull requests:

| Job | What it runs |
|---|---|
| Format | `cargo fmt --all -- --check` |
| Clippy | the library with every feature, with `lattice-plain` and `parallel`, and without the default features, all with `-D warnings` |
| Test | the suite with every feature and target and with `lattice-plain`, the pairing-based code, the light lattice tests and the UOV instantiation without the default features, and the lattice proofs in the pool whose threads keep Arm's DIT set (`parallel`) |
| No default features | `cargo build --no-default-features` |
| Docs | rustdoc with `-D warnings`, in both lattice builds |
| Minimum Supported Rust Version | `cargo check --all-features` with Rust 1.95.0 |
| Package | `cargo package --locked`, which needs every dependency on crates.io |
| Lattice | the lattice flow at `k = 1` with real Jali proofs, in release, in both lattice builds, and the check that each build proves and verifies in its own mode only |
| Constant time (UOV), Constant time (lattice), Constant time (curve, arm64) | `tests/ct_valgrind.rs` under Valgrind's Memcheck with every secret undefined: on x86-64 the pairing-based multiplications by secrets and a pairing of secret points (variants `curve` and `pairing`) with the four UOV variants, and the lattice backend with the features `ctgrind` of Jali and `ntru-trapdoor` (about 8 minutes on an AMD EPYC), and on AArch64 the variants `curve` and `pairing`. Memcheck must report nothing but the two branches of `bls12_381_plus` that `tests/ct_valgrind.supp` suppresses. |

The other heavy lattice tests are not part of CI, and neither is `demo/`, which pulls in the
VTA SDK: run `cargo test -p pcs-vetting-prototype` before changing it. Run the same commands
before proposing a change.

## Documentation

```bash
cargo docs
```

builds the API documentation with the `serde` layer, the `jali` re-export, the lattice and UOV
instantiations and rendered formulas, and opens it. It is an alias (`.cargo/config.toml`) that hands
`docs/katex-header.html` to rustdoc, as the `[package.metadata.docs.rs]` section of `Cargo.toml`
does for docs.rs. Formulas are written inside code (`` $`…`$ `` inline, `math` code blocks for
display) and rendered with [KaTeX](https://katex.org) loaded from a CDN; a plain `cargo doc`
shows their LaTeX source. The guides are in [`docs/`](./docs/README.md).

## Security notes and limitations

- **Research artifact.** Not audited. The pairing-based arithmetic is `bls12_381_plus`'s, which
  is constant time by design, and the crate's own regular Straus method multiplies by secret
  scalars (the verifiers alone, on public data, use the library's variable-time multi-scalar
  multiplication). With the feature `constant-time` these run with Arm's DIT set, and a
  statistical timing screening of every pairing-based operation with a secret, with sparse,
  dense and random scalars, finds no dependence on it (it found one in each on arkworks, and in
  the library's multi-scalar multiplication, before) ([constant-time
  notes](./docs/constant-time.md)). A screening is evidence, not a
  guarantee. With the feature `constant-time`, on by default, the lattice
  instantiation's computations on secrets in Jali 0.5.0 and `ntru-trapdoor` 0.2.2 run in constant
  time as far as checked, the crate's own lattice code reduces and compares secrets with masks
  and sets Arm's DIT, and Valgrind's Memcheck finds no branch and no memory address that depends
  on a secret in the lattice and UOV protocols and in the pairing-based multiplications by
  secrets, the pairing's two branches on inverses of nonzero values excepted ([Continuous
  integration](#continuous-integration)). The UOV code passes the timing screening on AArch64
  ([Constant-time behaviour](./docs/constant-time.md)).
- **The helper's decisions are inputs.** Root admission (`Decision::Root`) issues regardless of
  the policy; the integrity guarantees are relative to the root admissions of the honest helper
  (Remark "Root users and chaining"). Never derive the decision from the request.
- **At most once per identifier, as durable as the store.** `respond` records `id_Q` in the
  helper's `IssuanceStore` with one test-and-set before `BlindIssue` runs and releases nothing if
  the store fails. The default `IssuanceRecord` lives in memory: persist it, or implement the
  trait on durable storage ([Operating a helper](./docs/operating-a-helper.md)).
- **One deployment per object, one helper key per user.** The helper's key, a checked
  `HelperKey`, users, pending attestation requests and issuance states carry the digest of their
  `pp`, and every algorithm refuses them under another `pp`. A user's identifier is an evaluation
  at the identifier point `x_0 = H_id(⟨hvk⟩)` of ONE helper key, so a `User` (and a pending
  attestation request) also carries the fingerprint of its key and is refused under another; a
  user who reuses its key with another helper registers again (`register_reusing`). A `Σ-PS`
  credential is a signature under `hvk` and nothing else: do not serve two deployments with one
  key.
- **Attestations have no session context** (§4.2: "the attestation may be used in several
  credential requests"); they are bound to `pp`, `hvk` and the recipient's identifier through
  `x_Q`, and an attester answers only a request whose `π_id` it checked.
- **Received objects are re-validated.** Every algorithm checks that the group elements it
  receives are on the curve and in the prime-order subgroup and that tags lie in `T`, whatever
  way the object was built; decoding is validated and rejects trailing bytes. The helper accepts
  a request with `k` or more distinct valid tags among any number of attestations; it may limit
  that number as an operational bound on its work (`Policy::with_max_attestations`; no limit by
  default).
- **Not implemented:** revocation and expiry, the additional attributes of Remark "Additional
  attributes", threshold issuance, the SNARK-based variant.
- **Zeroization.** Secrets owned by the crate are wiped on drop (`zeroize`), print as
  `<redacted>` and are not `Clone` (the credential excepted), but field elements are `Copy` and
  temporaries may remain on the stack. The constant-time scalar multiplications (module `curve`)
  wipe the recoded digits of the scalars of a product or a sum (masks, keys), their tables and the
  entries they select before they return (feature `zeroize`). Without the feature
  `constant-time`, the products and sums with secret scalars take variable-time multiplications
  that copy the scalars into heap buffers they do not wipe, even with `zeroize`: `group`'s wNAF
  keeps the wNAF form of a scalar, and the library's variable-time sum the pairs of scalars and
  points and their signed digits.
- **No unsafe code** in this crate: `#![forbid(unsafe_code)]`. Its dependencies use `unsafe` code
  where they need it: side-channel-toolkit for the instructions that set Arm's DIT, Valgrind's
  requests and the volatile writes that wipe memory, Jali and `ntru-trapdoor` for their vector
  kernels (feature `simd`, chosen at run time, with the outputs of the portable code, and
  `JALI_SCALAR` keeps Jali's scalar code), and quadric-uov and voleith for vector instructions:
  on AArch64 NEON (`TBL` for GF(2⁸), `PMULL` for GF(2¹²⁸)) and the AES instructions, and on
  x86-64, chosen at run time, SSSE3, AVX2 or AVX-512 with GFNI for GF(2⁸), PCLMULQDQ or
  VPCLMULQDQ for GF(2¹²⁸), and AES-NI or VAES. Portable code runs elsewhere. All are tested to
  give the same outputs, and under AddressSanitizer on AArch64 and on an x86-64 AMD EPYC (AVX2,
  VPCLMULQDQ and VAES).
- **The lattice instantiation**: the helper's RNG must be the operating system's CSPRNG (the
  trapdoor is a function of it). A helper key answers at most `Q_max = 2^48` issuances and counts
  them in its encoding: run one live instance per key and store it before issuing
  (`Helper::to_bytes_reserving`). See
  [Operating a helper](./docs/operating-a-helper.md#the-lattice-instantiation-feature-lattice)
  and [Design notes](./docs/design-notes.md#the-lattice-instantiation-feature-lattice).
- **The UOV instantiation**: UOV's unforgeability is proved only for the variant salt-UOV, not
  for the recommended variant implemented here. With the feature `constant-time` (on by
  default), Valgrind's Memcheck finds no branch and no memory address in its code that depends on
  a secret but the retry of signing (x86-64, in CI), it compares its secrets in constant time,
  sets Arm's DIT while it computes on them, and passes the timing screening. With `zeroize` (on
  by default) it wipes them with the stack below them. See [Operating a
  helper](./docs/operating-a-helper.md#the-uov-instantiation-feature-uov) and [Design
  notes](./docs/design-notes.md#the-uov-instantiation-feature-uov).

## Additional resources

- [Operating a helper](./docs/operating-a-helper.md)
- [Design notes](./docs/design-notes.md)
- [Encodings and interoperability](./docs/encodings.md)
- [Testing and benchmarks](./docs/testing-and-benchmarks.md)
- [OpenVTC integration](./docs/openvtc-integration.md)
- [`demo/`](./demo/README.md) — a throwaway prototype of hidden-vetter admission on top of this
  crate's `pcreds`, with application contexts. A workspace member, not published

## License

Licensed under [MIT](./LICENSE).
