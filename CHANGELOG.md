# Changelog

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

## [0.3.0](https://github.com/OpenVTC/predicate-credential-system/compare/predicate-credential-system-v0.2.0...predicate-credential-system-v0.3.0) - 2026-12-10

### Other

- *(deps)* bump p521 to 0.14.1 (RUSTSEC-2026-0662) ([#16](https://github.com/OpenVTC/predicate-credential-system/pull/16))
- *(deps)* bump serde_json to 1.0.157 (RUSTSEC-2026-0649, RUSTSEC-2026-0650) ([#15](https://github.com/OpenVTC/predicate-credential-system/pull/15))
- *(deps)* lock affinidi-net-guard 0.1.4 ([#14](https://github.com/OpenVTC/predicate-credential-system/pull/14))
- *(kiprf)* [**breaking**] remove the unused TagMatrix::ROWS and TagMatrix::COLUMNS ([#13](https://github.com/OpenVTC/predicate-credential-system/pull/13))

## [0.2.0](https://github.com/OpenVTC/predicate-credential-system/compare/predicate-credential-system-v0.1.0...predicate-credential-system-v0.2.0) - 2026-12-03

Breaking release. The protocol is now pcreds, the curve layer moves from arkworks to
`bls12_381_plus`, and the features `constant-time`, `zeroize` and `uov` are on by default.

### Added

- [**breaking**] `bls12_381_plus`, the UOV instantiation and constant time by default ([#9](https://github.com/OpenVTC/predicate-credential-system/pull/9))
  - The pairing instantiation runs on `bls12_381_plus` 0.10.1 instead of arkworks, with the same
    encodings and Fiat–Shamir transcripts.
  - The UOV instantiation (`Σ-UOV`, `Tag_Hash`, VOLE-in-the-head proofs) is behind the feature
    `uov`, which is on by default.
  - The features `constant-time` and `zeroize` are on by default. Secrets of the UOV backend are
    compared in constant time and wiped, including their decoding buffers.
- [**breaking**] move to pcreds with Jali 0.3.0 and application contexts

### Fixed

- *(deps)* url 2.5.9 for RUSTSEC-2026-0592 ([#6](https://github.com/OpenVTC/predicate-credential-system/pull/6)), as already shipped in 0.1.1
- *(pcreds)* separate empty and absent attestation contexts in π_iss
- *(demo)* address review findings on the pcreds port

### Other

- *(deps)* update dependencies to the latest compatible releases ([#10](https://github.com/OpenVTC/predicate-credential-system/pull/10))
- *(deps)* take affinidi-did-resolver-cache-sdk 0.8.40 — a deactivated did:webvh no longer resolves
- *(release)* mark pcs-vetting-prototype publish = false for release-plz ([#8](https://github.com/OpenVTC/predicate-credential-system/pull/8))

## [0.1.1](https://github.com/OpenVTC/predicate-credential-system/compare/predicate-credential-system-v0.1.0...predicate-credential-system-v0.1.1) - 2026-11-25

Maintenance release on the 0.1 line. No API or behaviour change from 0.1.0.

### Fixed

- *(deps)* take `url` 2.5.9 in `Cargo.lock` for [RUSTSEC-2026-0592](https://rustsec.org/advisories/RUSTSEC-2026-0592.html).
  `url` is not a dependency of the published crate (it reaches the workspace only through the
  unpublished `demo/` prototype's `vta-sdk`), so consumers of `predicate-credential-system` were
  never exposed through this crate.

### Other

- *(release)* mark the unpublished `pcs-vetting-prototype` as `publish = false` in
  `release-plz.toml`, so release-plz no longer refuses to run.

## [0.1.0](https://github.com/OpenVTC/predicate-credential-system/releases/tag/predicate-credential-system-v0.1.0)

- Initial release.
