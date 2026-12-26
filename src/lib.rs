//! # Predicate credentials
//!
//! A Rust rendering of the *predicate credentials* (PCreds) of the accompanying paper: a helper
//! issues a credential to a user once enough credentialed users attest for it (for the
//! threshold policy: `k` distinct credentialed users), without learning who they are, and the
//! user then proves anonymously that it is credentialed or that a message comes from a
//! credentialed user. Security is defined by an ideal functionality, `F_PCreds`, which the
//! protocol `Π_PCreds` realizes; the protocol is generic over a credential base, a key-injective
//! PRF ("tag") and a NIZK.
//!
//! ## Paper-to-module map
//!
//! | Paper | Module |
//! |---|---|
//! | random oracles `H_1` (§2.3), `H_id` and `H_req` (§4.2), hash to group (§5.1.1) | [`hash`] |
//! | §2.3 sigma protocols, generalized Schnorr, Fiat-Shamir | [`sigma`] |
//! | §3.1 key-injective PRFs; §5.1 `Tag_DDH`, `Tag_DY` (and the short-key `Tag_LWR`) | [`kiprf`] |
//! | §3.2 credential bases; §5.2.1–5.2.2 `Σ-PS`, `Σ-BBS` | [`pcreds::pairing::base`] |
//! | §4.1 the ideal functionality `F_PCreds`; §4.2 the protocol `Π_PCreds` | [`pcreds`]: [`pcreds::Protocol`], generic over a [`pcreds::Backend`] |
//! | §4.2 the relations `R_Tag`, `R_att`, `R_iss`, `R_Possess` and the proof contexts | [`pcreds::pairing::PairingBackend`], [`pcreds::Protocol::issuance_context`] and the other contexts |
//! | §6 the sizes of attestations, requests and proofs | [`pcreds::codec`] (fixed-format encoding) |
//! | §5.2.3 the post-quantum instantiation: `Σ-vSIS`, the short-key `Tag_LWR` (§5.1.3), lattice proofs (feature `lattice`) | `pcreds::lattice` (`LatticeBackend`, `base`), `kiprf::lwr`, `lattice` |
//! | §5.2.4 the UOV instantiation: `Σ-UOV`, `Tag_Hash` (§5.1.4), VOLE-in-the-head proofs (feature `uov`) | `pcreds::uov` (`UovBackend`, `base`), `kiprf::hash`, the crates `uov` (quadric-uov) and `voleith` |
//!
//! Supporting modules: [`error`] (every `⊥` of the paper is an [`Error`]) and
//! [`serialization`] (the byte encoding of protocol objects, and JSON forms with the feature
//! `serde`). With the feature `jali`, the standalone lattice zero-knowledge library Jali is
//! re-exported as `jali`; with the feature `lattice`, the module `lattice` holds the shared
//! foundations of the post-quantum instantiation (the parameter set, the ring types, the random
//! oracles and Jali's embedded parameter and extraction sets), and `pcreds::lattice` its backend.
//! With the feature `uov`, `pcreds::uov` is the backend of the UOV instantiation, on the crates
//! `uov` (UOV signatures, the crates.io package `quadric-uov`) and `voleith` (VOLE-in-the-head
//! proofs), pinned crates.io dependencies.
//!
//! ## Getting started
//!
//! [`pcreds::Protocol`] is the protocol; its methods are the steps of the interfaces of
//! `F_PCreds` (`Register`, `AttestationRequest`, `AttestationRequestResponse`,
//! `CredentialRequest`, `CredentialRequestResponse`, `Prove`, `Verify`). The module docs of
//! [`pcreds`] map the functionality to the methods and contain a complete flow (root admission,
//! attestations, issuance, a membership proof) for the paper's main instantiation
//! `Σ-PS + Tag_DDH` over BLS12-381 ([`pcreds::pairing::PairingProtocol`]); `tests/pcreds.rs`
//! and `tests/pcreds_correctness.rs` run it, with chaining, for every pair, and the benchmarks
//! print the sizes of all objects. The pairing-based bases `Σ-PS` and `Σ-BBS` are supported,
//! each with `Tag_DDH` or `Tag_DY`.
//!
//! The post-quantum instantiation is the second backend, `pcreds::lattice::LatticeBackend`
//! (feature `lattice`): the lattice base `Σ-vSIS` with an NTRU trapdoor (the sibling crate
//! `ntru-trapdoor`), the short-key LWR tag, and Jali proofs, under the same
//! [`pcreds::Protocol`]. An attestation is a proof of 504.6 KB in the default, straight-line
//! extractable build (90.5 KB with the feature `lattice-plain`) that takes about 1.4 s to make
//! and 0.7 s to check at one thread on an AMD EPYC with AVX2, with up to about 0.25 GB of memory.
//!
//! The UOV instantiation is the third backend, `pcreds::uov::UovBackend` (feature `uov`): the
//! base `Σ-UOV`, a UOV signature (uov-Ip of the round-3 specification) on a SHAKE256
//! commitment, the hash tag `Tag_Hash` and VOLE-in-the-head proofs, under the same
//! [`pcreds::Protocol`]. An attestation is a proof of 33.7 KB in the variant `Small` (48.3 KB in
//! `Fast`) that takes 13.5 ms to make and 7.3 ms to check (7.8 ms and 1.8 ms in `Fast`) on an
//! Apple M4.
//!
//! ## Conventions
//!
//! * The paper writes groups multiplicatively (`g^x`); the code is additive (`g * x`). Doc
//!   comments quote the paper's multiplicative formulas.
//! * Pairing-based code is generic over `E: curve::Pairing` and its groups over
//!   [`curve::PrimeGroup`], traits on top of zkcrypto's `ff` and `group`. [`curve`] implements
//!   them for BLS12-381 with `bls12_381_plus`, whose arithmetic is constant time. The other
//!   modules that name the concrete curve are [`hash::bls12_381`] (hash to curve) and
//!   [`pcreds::pairing::ietf`] (IETF BBS).
//! * Randomized algorithms take an explicit `rng: &mut R` with
//!   `R: RngCore + CryptoRng + ?Sized` (the traits of `rand_core` 0.6, i.e. rand 0.8), so a
//!   trait object works as well as a concrete generator. There is no hidden system RNG.
//! * `⊥` is `Err(`[`Error`]`)` (or `None` for a tag evaluation). Verifiers return `bool` (or a
//!   `Result` naming the reason of a rejection, in the `check_*` methods) and do not panic on
//!   adversarial input.
//! * Decoding accepts the identity point and the zero scalar, so every non-degeneracy
//!   requirement of the paper (`t ≠ 1`, `σ'_1 ≠ 1`, ...) is an explicit check of the verifier of
//!   the corresponding relation, and so is the admissibility of a helper key
//!   ([`pcreds::Protocol::helper_key`]).
//! * The cargo feature `test-utils` (off by default, switched on for `cargo test` by the crate's
//!   dev-dependency on itself) exposes test helpers: the INSECURE oracle of `hash::testing`.
//!
//! ## Formulas
//!
//! Doc comments quote the paper's formulas as plain text (`g_1^usk`, `e(σ_1, X̃) = …`), which
//! reads in an editor and in every build of the documentation. In addition, the central
//! equations of a module are typeset under the heading "In formulas", e.g. in [`kiprf::ddh`],
//! [`kiprf::dy`] and [`sigma`]. Math is written inside code, inline as `` $`…`$ `` and
//! displayed as a code block with the language tag `math`, so that Markdown leaves the LaTeX
//! source alone. `cargo docs` (an alias defined in `.cargo/config.toml`) and docs.rs render it
//! with KaTeX through `docs/katex-header.html`; a plain `cargo doc` shows the LaTeX source
//! instead. A sample: $`t_{P \to Q} = \mathsf{Tag}(usk_P, x_Q)`$.
//!
//! ## Limitations
//!
//! * **Research artifact.** Not audited (the README, "Security notes and limitations"). Secret
//!   scalars are wiped on drop where this crate owns them, but field elements are `Copy` and
//!   temporaries may stay on the stack.
//! * **The lattice instantiation** (feature `lattice`) proves by default with Jali's
//!   straight-line extractable proofs (Katsumata's transform), which give the straight-line
//!   extraction that the protocol needs. The feature `lattice-plain` gives shorter proofs without
//!   the transform, for measurements, which lack it. The parameters meet the paper's base lemma
//!   (the request pseudorandom under MLWE, `s ≠ 0` extracted exactly), and the one-more
//!   assumption is not estimated at these parameters (`pcreds::lattice`, "The paper's
//!   instantiation").
//! * **The UOV instantiation** (feature `uov`, on by default) proves with VOLE-in-the-head on the
//!   building blocks of FAEST v2 (`voleith`), with constraints of degree 16 in the variants
//!   `Small` and `Fast` and of degree 2 in `SmallDegree2` and `FastDegree2`.
//! * **Out of scope**: the SNARK-based variant.

// docs.rs builds with `--cfg docsrs` on nightly: feature-gated items get an "Available on crate
// feature …" badge. Stable builds never see the attribute.
#![cfg_attr(docsrs, feature(doc_cfg))]
#![forbid(unsafe_code)]
#![deny(missing_docs)]
#![warn(rust_2018_idioms, missing_debug_implementations)]
// Naming policy: in struct, trait and type-alias names the acronyms of schemes, primitives and
// assumptions keep the paper's capitalisation (PS, BBS, DY, DDH, LWR, KIPRF, FS for Fiat-Shamir):
// `BBS`, `DDH`, `KIPRF`, `FSProof`. The instantiations carry the bare acronym, without the
// paper's `Σ-` / `Tag_` prefix: the credential bases are `pcreds::pairing::{PS, BBS}`, the tags
// are `kiprf::{DDH, DY}`, so that a scheme reads
// `PairingProtocol<Bls12_381, PS, DDH<G1Projective, G1Hasher>>`. Function, module and file names
// stay snake_case / lowercase. clippy would prefer `Bbs`-style names, hence this allowance.
#![allow(clippy::upper_case_acronyms)]

pub mod curve;
pub mod error;
pub mod hash;
pub mod kiprf;
#[cfg(feature = "lattice")]
pub mod lattice;
pub mod pcreds;
mod sample;
pub mod serialization;
pub mod sigma;
pub mod wipe;

pub use crate::error::Error;

/// Jali, the standalone lattice zero-knowledge library (<https://github.com/etairi/jali>),
/// re-exported with the feature `jali`. It is the proof backend of the post-quantum
/// instantiation (feature `lattice`).
#[cfg(feature = "jali")]
pub use jali;

/// Compiles and runs the Rust code blocks of `README.md` under `cargo test --doc`, so that the
/// examples shown there cannot drift away from the API. Not part of the library.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
pub struct ReadmeDoctests;

/// The same for the guide `docs/operating-a-helper.md`.
#[cfg(doctest)]
#[doc = include_str!("../docs/operating-a-helper.md")]
pub struct HelperGuideDoctests;
