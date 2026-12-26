# Constant-time behaviour: audit and screening

The crate is meant to be deployed, so its secret-dependent code should run in constant time. This
note lists where secrets drive arithmetic, who can time each place, and what a statistical
screening measured, before and after the pairing-based instantiations moved from arkworks 0.6 to
`bls12_381_plus` 0.10 (module `curve`) and their sums of products to the library's constant-time
multi-scalar multiplication. It is an audit with a screening, not a guarantee.

## Method

`benches/dudect.rs` follows dudect (Reparaz, Balasch and Verbauwhede, "Dude, is my code constant
time?", DATE 2017). For each target the secret input is FIXED (class 0) or RANDOM for every call
(class 1), the classes interleaved in a random order, and Welch's t-test compares the timings, raw
and cropped at 20 percentiles of a warm-up run. |t| > 4.5 means the running time depends on the
secret, |t| > 10 that it certainly does. Below 4.5 no dependence was found at that number of
measurements, which is evidence, not proof.

```text
cargo bench --bench dudect                                # every target, about a minute
cargo bench --bench dudect --features lattice,uov         # with the lattice and UOV targets
cargo bench --bench dudect --features uov -- "GF(2^8)"    # the field arithmetic of uov
DUDECT_DIT=1 cargo bench --bench dudect --features uov -- "GF(2^8)"   # the same with Arm's DIT set
# x86-64 or AArch64 Linux: the pairing-based multiplications and the UOV instantiation under
# Valgrind's Memcheck, every secret undefined
cargo test --release --features uov,constant-time,ctgrind --test ct_valgrind --no-run
valgrind --error-exitcode=1 --track-origins=yes --suppressions=tests/ct_valgrind.supp <the binary that cargo names>
DUDECT_SCALE=10 cargo bench --bench dudect -- vSIS        # one group, 10x longer
```

Points of method:

- **A fixed key against random keys can miss a leak.** In `Σ-BBS`'s `BlindIssue` the secret enters
  through `x + e`, with `e` fresh and public. Since `e` is uniform, `x + e` is uniform in both
  classes, so that test cannot see the dependence, although an attacker who reads `e` in each reply
  can. The harness therefore also screens the core `C^{1/(x+e)}` with `x + e` itself fixed or
  random.
- **Cache residency can fake a leak.** A fixed key used in half the calls stays in the cache,
  random keys from a pool do not. For `Σ-vSIS`, whose expanded keys are large, this gave |t| = 8.3
  at first. With 16 separately decoded copies of the fixed key in class 0, so that both classes
  rotate through 16 allocations, the effect disappears. The expanded keys of `Σ-UOV` (about
  278 KB) show the same effect: |t| from 21.5 to 31.6 with one fixed key in three runs, at most
  2.3 with 16 copies.
- **The preparation of an input can fake a leak.** The harness first prepared each input right
  before its timed call. For the pairing, the random class's preparation is a scalar
  multiplication and the fixed class's none, and that work slowed the next pairing by about
  1 µs: |t| from 4.7 to 10.5 in five runs on 2026-11-25. A control with the same point in both
  classes and the same one-sided preparation flagged too (|t| = 6.7 and 8.9), and the same
  preparation in both classes did not (|t| = 1.0 and 1.4). The inputs of 64 measurements are now
  prepared before any of them is timed, and each block opens with one untimed call, so every
  timed call follows a call of the same operation. The control is part of the screening and must
  pass.
- **The processor can time a value by its history.** The scalar product of GF(2⁸), without a
  branch or a secret address in its code, gives |t| = 33.5 with one operand fixed at 0 against
  uniform and 24.5 at 0x53 against uniform, but 1.0 with 0 in one class and 0x53 in the other
  (2026-11-25, `DUDECT_SCALE=2`). Its time depends on whether the operand changed since the last
  call, not on its value. That is what a load value predictor produces, and the M3, M4 and A17 Pro
  have one, which trains on load instructions whose value stays constant (Kim, Chuang, Genkin and
  Yarom, "FLOP: Breaking the Apple M3 CPU via False Load Output Predictions", USENIX Security
  2025). The field arithmetic is therefore screened in four tests per primitive (`field_screen`):
  0 and 0x53 against uniform, then 0 against 0x53 and against 0xff, both fixed. A dependence on
  the value fails the last two, a dependence on the history only the first two. DIT
  (`DUDECT_DIT=1`) weakens the effect on the M4 but does not remove it: at 256 calls per
  measurement the inverse gives |t| = 31.8 with DIT and 44.7 without, the product of an operand
  alone 17.4 and 35.2, while every test of two fixed values passes in both. At 64 calls the
  inverse passes with DIT (1.6 against 17.2 without), which a longer batch shows to be no
  absence of the effect (2026-11-27, `DUDECT_SCALE=2`, on AC power).

## Results with `bls12_381_plus` and its multi-scalar multiplication

2026-11-25, Apple M4 (4 performance and 6 efficiency cores, 16 GiB, macOS 27.2.1), rustc
1.100.0, version 0.1.1 (commit `319469a`) with the inputs prepared ahead of the timed calls,
`DUDECT_SCALE=2`, on AC power with a load average of about 3.0. Load adds noise to both classes
alike: it can hide a small leak, it cannot create or remove the difference between the classes.
The times are therefore not performance figures.

| target | secret | fixed | random | max \|t\| | verdict |
|---|---|---:|---:|---:|---|
| `G_1` scalar multiplication | scalar | 195.7 µs | 196.4 µs | 1.6 | none found |
| `G_2` scalar multiplication | scalar | 510.7 µs | 509.9 µs | 1.7 | none found |
| `G_1` multi-scalar multiplication, 2 terms | scalars | 155.2 µs | 155.3 µs | 0.7 | none found |
| `G_1` multi-scalar multiplication, 4 terms | scalars | 234.0 µs | 233.5 µs | 2.3 | none found |
| `G_2` multi-scalar multiplication, 2 terms | scalars | 394.9 µs | 395.2 µs | 2.0 | none found |
| `F_r` inversion | element | 5.76 µs | 5.76 µs | 2.0 | none found |
| `F_r` multiplication (×256) | operand | 3.90 µs | 3.88 µs | 1.7 | none found |
| pairing, secret `G_1` input | point | 710.0 µs | 709.7 µs | 2.0 | none found |
| pairing, the same point in both classes (control) | none | 708.8 µs | 708.4 µs | 1.9 | none found |
| `Tag_DDH` evaluation | `usk` | 384.0 µs | 379.7 µs | 1.4 | none found |
| `Tag_DY` evaluation | `usk` | 200.5 µs | 200.2 µs | 2.8 | none found |
| `Σ-PS` `BlindIssue` | signing key | 415.4 µs | 415.6 µs | 1.1 | none found |
| `Σ-BBS` `BlindIssue`, key fixed or random | signing key | 266.0 µs | 266.6 µs | 4.0 | blind (above) |
| `Σ-BBS` `BlindIssue` core, `x + e` fixed or random | `x + e` | 199.9 µs | 200.2 µs | 2.4 | none found |
| `Σ-PS` `PrepareIssue` | `(usk, τ)` | 156.4 µs | 156.1 µs | 2.5 | none found |
| `Σ-BBS` `PrepareIssue` | `(usk, τ)` | 157.7 µs | 158.2 µs | 1.9 | none found |
| `Σ-PS` `ReRand` | `(r, t)` | 359.1 µs | 357.8 µs | 2.0 | none found |
| `Σ-BBS` `ReRand` | `(r_1, r_2)` | 548.2 µs | 548.1 µs | 1.6 | none found |
| attestation, `Σ-PS` with `Tag_DDH` | masks, `(r, t)` | 4.389 ms | 4.373 ms | 2.4 | none found |
| attestation, `Σ-BBS` with `Tag_DDH` | masks, `(r_1, r_2)` | 2.847 ms | 2.849 ms | 1.6 | none found |
| `Σ-vSIS` `BlindIssue`, one fixed key against a pool | trapdoor | 214.0 µs | 214.5 µs | 3.5 | the cache effect (above), below 4.5 this time |
| `Σ-vSIS` `BlindIssue`, 16 copies against 16 keys | trapdoor | 214.8 µs | 214.6 µs | 1.8 | none found |
| `Σ-vSIS` `BlindIssue`, the same key in both classes (control) | none | 214.9 µs | 215.4 µs | 3.8 | none found |
| `Tag_LWR` evaluation | `usk` | 9.26 µs | 9.24 µs | 1.3 | none found |

The UOV targets (feature `uov`), the same day at `DUDECT_SCALE=2`, on battery power with Low
Power Mode off at a load average of 3.7 to 4.8, with the products without tables, the
comparisons in constant time, the wiping of temporaries and the masks behind an optimization
barrier (commit `c6c5495`):

| target | secret | fixed | random | max \|t\| | verdict |
|---|---|---:|---:|---:|---|
| `Σ-UOV` `BlindIssue`, one fixed key against a pool | signing key | 32.12 µs | 32.87 µs | 23.9 | the cache effect (above) |
| `Σ-UOV` `BlindIssue`, 16 copies against 16 keys | signing key | 33.12 µs | 33.12 µs | 1.7 | none found |
| `Σ-UOV` `BlindIssue`, the same key in both classes (control) | none | 33.79 µs | 33.71 µs | 1.3 | none found |
| `Tag_Hash` evaluation | `usk` | 156.7 ns | 156.7 ns | 3.2 | none found |
| `Σ-UOV` `PrepareIssue` | `(usk, ρ)` | 151.9 ns | 151.3 ns | 2.9 | none found |
| `Σ-UOV` `Verify` by the holder | the credential | 9.65 µs | 9.62 µs | 2.0 | none found |
| attestation, `UovBackend<Fast>` | `usk` and the credential | 11.048 ms | 11.032 ms | 2.4 | none found |

With DIT set by the code itself (commit `e1576c9`, 2026-11-27, `DUDECT_SCALE=2`, on AC power at a
load average of 4.9 to 5.3, with other work on the machine that slowed every operation by about a
third), the verdicts are the same: `BlindIssue` |t| = 17.5 with one fixed key, 2.0 with 16
copies and 1.6 with the same key in both classes, `Tag_Hash` 1.0, `PrepareIssue` 1.9, `Verify`
2.5 and the attestation 1.6. The three other provers, the same day on the same code (commit
`55581f1`), with a fixed member or one of eight others and fresh coins in both classes: an
attestation request (`usk`) 4.614 against 4.603 ms, |t| = 1.7, a credential request (`usk`, a
fresh `ρ`) 8.525 against 8.535 ms, 1.4, and a membership proof (`usk` and the credential) 10.358
against 9.978 ms, 2.4, none found.

The arithmetic of GF(2⁸) under signing (`uov_field`), the same run as the table above, with the
max |t| of the four tests of each primitive:

| primitive | run by | 0 vs uniform | 0x53 vs uniform | 0 vs 0x53 | 0 vs 0xff | reading |
|---|---|---:|---:|---:|---:|---|
| scalar product (an operand) | every target | 33.5 | 24.5 | 1.0 | 1.5 | the history |
| inverse (a pivot) | every target | 21.1 | 21.1 | 1.5 | 2.2 | the history |
| portable product, 46 bytes (the scalar) | x86-64 | 2.7 | 1.0 | 2.8 | 1.6 | none found |
| portable product, 2025 bytes (the scalar) | x86-64 | 1.8 | 2.8 | 1.2 | 2.4 | none found |
| portable product, 46 bytes (the vector) | x86-64 | 4.2 | 1.5 | 3.6 | 3.0 | none found |
| portable vinegar product (`dot_entries`) | x86-64 | 3.0 | 2.4 | 1.7 | 2.5 | none found |
| scaling of a row, repeated on its output | every target | 9.1 | 1.4 | 8.0 | 7.9 | an all-zero row |
| scaling of a row, a fresh row per call | every target | 1.3 | 1.2 | 2.0 | 2.2 | none found |
| NEON product, 2025 bytes (the scalar) | AArch64 | 1.6 | 2.1 | 0.7 | 2.7 | none found |
| NEON product, 46 bytes (the vector) | AArch64 | 1.1 | 1.5 | 0.7 | 1.4 | none found |

The two rows of the scaling come from a later run of the same code, in which they ran side by
side. The portable path was compiled for AArch64 here, so its rows test its design, and its
x86-64 code was read instead (next section). Repeated on its own output, the scaling by 0 works
on an all-zero row from the second call on, and that row is timed differently (|t| = 12.0 at
`DUDECT_SCALE=4`), while a zero scalar on a fresh row is not. The row that signing scales starts
with a nonzero pivot whenever its system is solvable, so it is never zero. Before the masks went
behind the barrier, the vinegar product flagged all-zero data as well (|t| up to 7.9 at
`DUDECT_SCALE=4`), and after it, it passes. The two rows marked "the history" are the effect of
the processor described under the method.

On x86-64, the same targets ran on an AMD EPYC Milan (Zen 3, a KVM guest of 128 cores at a load
average of 97, the process pinned to one core, Ubuntu 24.04, rustc 1.100.0, commit `55581f1`,
2026-11-27), at `DUDECT_SCALE=2` but for three of the provers at 0.5 (750 measurements each, as a
proof took up to 0.3 s there). `BlindIssue` gives |t| = 2.3 with one fixed key, so no cache
effect here, 1.6 with 16 copies and 2.3 with the same key in both classes, `Tag_Hash` 2.4,
`PrepareIssue` 2.6, `Verify` 1.1, the attestation 1.0, the attestation request 1.4, the
credential request 0.8 and the membership proof 0.5: none found. The 44 tests of the field
arithmetic all pass, at most |t| = 3.7, the portable products that x86-64 runs among them. The
effects of the M4 on the scalar product, the inverse and the scaling of an all-zero row do not
show on Zen 3. Everything is much slower there (`docs/testing-and-benchmarks.md`).

The screening of 2026-11-24, with each input prepared right before its call (the code with the
multi-scalar multiplication, after commit `7f5810a`, on battery power with a load average
between 4.0 and 8.3), gave the same verdicts, the pairing at |t| = 2.4.

Every pairing-based operation with a secret that was screened shows no dependence of its running
time on the secret, where every one of them leaked on arkworks (below). The multi-scalar
multiplication was screened on fixed sparse scalars (`2^254`, one nonzero signed digit each,
which a variable-time Straus method would almost entirely skip) against random ones. The port
before the multi-scalar multiplication (commit `7f5810a`, one multiplication per term) passed
the same screening, every pairing-based target at max |t| ≤ 2.6. `bls12_381_plus` 0.10.0 alone
passed it at four to ten times the measurements (its four rows at `DUDECT_SCALE=4`, the pairing
also at 10: max |t| between 1.5 and 2.3 at 8,000 to 80,000 measurements). The lattice rows did
not change, as their code did not.

Screened again on 2026-12-02, with `--features constant-time`, `bls12_381_plus` 0.10.0
alternated with 0.10.1 (whose `elliptic-curve-tools` 0.4.0 wipes the digits of the
multiplication), rustc 1.100.1, on AC power with a load average of 2.8 to 7.1. The sum of two
terms in `G_1` passed all 10 runs. The sum of four terms flagged in 4 of 5 runs of 0.10.0 and in
2 of 6 of 0.10.1 at `DUDECT_SCALE=4` (max |t| 6.4 to 9.0, always at the two lowest crops), and
at scale 16 it passed on 0.10.0 (2.7) and flagged on 0.10.1 (7.4). With Arm's DIT set
(`DUDECT_DIT=1`) it passed all 12 runs, 10 at scale 4 and 2 at scale 16 (max |t| 1.5 to 2.8),
which ran after the others at a similar load. So the flags predate 0.10.1 and do not come from
the wiping. They do not grow with the number of measurements as a steady dependence would, and
DIT removed them in these runs. Two explanations fit: a dependence on the values (the fixed
class's sparse scalars select the identity, whose `X` and `Z` coordinates are zero, in most
additions), or the processor's history effect described under the method (the fixed class
repeats its values). A screening with two fixed classes would tell them apart; the next section
does, and resolves it.

## The regular Straus method (`PrimeGroup::mul_ct`, `PrimeGroup::multi_scalar_mul`)

After 0.2.0 the crate no longer uses `bls12_381_plus`'s scalar multiplications on secrets. A
product `x·P` (`PrimeGroup::mul_ct`) and a sum of products `Σ x_i·P_i`
(`PrimeGroup::multi_scalar_mul`) with a secret scalar or point both take the crate's Straus method
on the regular (Joye–Tunstall) recoding of the scalars (`regular_straus`, module `curve`):

- each scalar `k` is replaced by `p − k` if it is even, and its point negated, with constant-time
  selections (zero becomes `p`), so it is odd; it is then recoded into 51 signed odd digits in
  `[−31, 31]` (windows of 5 bits), none of them zero;
- each point gets a table of its odd multiples `P, 3P, …, 31P`, every entry of which is read with
  a constant-time selection at every digit, and the entry is negated with a constant-time
  selection;
- the accumulator starts from the top digits and takes 5 doublings and one addition per term and
  digit. No digit is zero, so no table entry is the identity, whose `X` and `Z` coordinates are
  zero (the accumulator still may be, when terms cancel).
- the points must be in the prime-order subgroup: for an even scalar the method computes
  `(p − k) · (−P)`, which is `k · P` only when `p · P` is the identity. BLS12-381's curves have
  cofactors, so they hold other points. Every point that the crate multiplies by a secret is a
  generator, a hash to the curve, a combination of such points or a received point that passed
  the subgroup check (decoding, `PrimeGroup::is_valid`, `admissible_key`). For a point outside
  the subgroup the result of an even scalar is off by `p · P`, which gives away its parity.

With the feature `constant-time`, these multiplications and `multi_pairing` run with Arm's DIT
set (side-channel-toolkit's guard). With `zeroize`, the digits, the tables and the selected entry
are wiped before they return. The results are the group's `*` and sum of products, at every
window width from 2 to 7 and with the identity, equal points, `0` and `±1` among the inputs (unit
tests in module `curve`), so no output of the crate changes. Without the feature
`constant-time`, both are the library's variable-time wNAF and multi-scalar multiplication.

Why. A screening with two fixed classes (`benches/dudect.rs`: sparse scalars `2^254` against
dense ones, and dense against random) separates a dependence on the values from the processor's
history effect: only the first pair differs in value structure. On an Apple M5 Max
(2026-12-02, rustc 1.100.1, `DUDECT_SCALE=2`, load average 3 to 9), the library's
`sum_of_products` flagged sparse against dense (|t| up to 29.6) and passed dense against random,
so its time depends on the values: its zero digits select the identity. A first fixed-window
`mul_ct` with unsigned digits and the identity at digit 0 flagged the same way in `G_1` (|t| 6.1
to 7.4), and signed odd digits removed that flag. The regular Straus method (max |t|, above 4.5 is
a leak):

| target | no DIT, run 1 | run 2 | run 3 | DIT set by the code, runs 1–3 |
|---|---:|---:|---:|---:|
| `G_1` sum of 4 terms, sparse vs dense | 4.30 | 4.97 | 5.23 | 1.12 / 1.50 / 1.91 |
| `G_1` sum of 4 terms, dense vs random | 1.77 | 2.06 | 2.11 | 1.31 / 1.40 / 1.55 |
| `G_2` sum of 2 terms, sparse vs dense | 2.16 | 1.07 | 1.51 | 0.98 / 1.13 / 2.01 |
| `G_2` sum of 2 terms, dense vs random | 1.42 | 1.39 | 1.19 | 0.89 / 1.82 / 2.05 |

Without DIT the sum of four terms in `G_1` stays at the threshold. The control, the library's
unchanged double-and-add-always `G_1` `*`, which has no table and no zero digit, flagged 17 to 33
in the same runs without DIT, so the residue is the processor's, not the method's: the Apple M
series' data memory-dependent prefetcher (GoFetch, 2024) and load-value predictor (FLOP, 2025)
react to the values in memory, and the GoFetch authors observed that DIT turns the prefetcher off
on the M3 (not on the M1 and M2, and they report nothing on later chips). With DIT set by the code itself, every pairing-based target of
`benches/dudect.rs` passed three runs (max |t| 3.18), the protocol targets included (max 2.54).
These are observations of the researchers and of this screening, not guarantees from Apple.

Cost. Windows of 2 to 6 bits were measured; 5 is the fastest. A single multiplication takes 0.56
to 0.58 times the time of the library's `*` (`G_1` and `G_2`), and a sum about 0.95 times that of
`sum_of_products`. In `benches/pcreds.rs` against `main` (the median of three rounds), a proof
takes 0.84 to 0.87 times its time, an attestation about 0.85, `request` 0.88 to 0.92, a tag's
evaluation 0.59 to 0.75, `BlindIssue` 0.68 to 0.78 and `Unblind` 0.84 to 0.91; verification,
which takes the variable-time path and DIT around the pairings only, is unchanged (1.00).

Memcheck. `tests/ct_valgrind.rs` runs these multiplications with secret scalars and a secret
point (variant `curve`: `mul_ct` in `G_1` and `G_2`, a sum of four terms in `G_1` and one of two
terms in `G_2` with a secret point among them) and a pairing of a secret `G_1` and a secret
`G_2` point (variant `pairing`) under Valgrind's Memcheck. On x86-64 (an AMD EPYC, rustc
1.100.0, 2026-12-04) `curve` reports nothing. `pairing` reports two branches of
`bls12_381_plus`, each the `CtOption::unwrap` of an inverse: in `G1Projective::batch_normalize`,
of the product of the z-coordinates of the points that are not the identity, and in the final
exponentiation, of the Miller loop result. Neither input is ever zero, so the branches always go
the same way and reveal nothing. `tests/ct_valgrind.supp` suppresses these two frames and
nothing else, and with it the pairing reports nothing. CI runs both variants on x86-64 (job
`ct-valgrind`) and on AArch64 (job `ct-valgrind-arm64`).

## The screening after 0.2.0

The same screening ran again on 2026-12-26 with the releases that the crate pins after 0.2.0
(quadric-uov 0.3.0, voleith 0.5.0, Jali 0.5.0, `ntru-trapdoor` 0.2.2), all 87 targets three
times (rustc 1.101.0, `cargo bench --bench dudect --features lattice`, scale 1), pinned to one
core of an AMD EPYC Milan that other jobs left free on a host at a load of 250. The 26 targets
of the curve and the pairing-based protocols gave at most |t| = 3.0, the 40 of the arithmetic of
GF(2⁸) 3.2. `BlindIssue` with one fixed key against a pool was flagged in every run, |t| from
10.7 to 15.3 for `Σ-vSIS` and from 39.5 to 57.9 for `Σ-UOV`, as it was with the releases of
0.2.0 in three runs beside them (12.6 to 13.7 and 19.5 to 35.2). With 16 copies of the key it
gave at most 2.5 and with the same key in both classes 3.0, so this is the cache effect of the
section "Method". It shows on the EPYC since signing has vector code there (35 µs now and 87 µs
in 0.2.0) and did not with the portable code (0.48 ms, above). The holder's check of `Σ-UOV`
with one fixed credential against a pool was flagged in one run (6.4, 2.3 and 1.4, and 4.0, 4.3
and 3.4 with the releases of 0.2.0), and with 64 copies or by value in none (at most 2.1). That
design has flagged before, at a larger scale ("What the move cost, and what is left"). Every
other target of the two protocols stayed at or below 3.7. The screening found nothing new on
this machine. For AArch64, the research crate (etairi/predicate-credential-system) ran its
screening with the same releases on the M4, with no new flag.

## The features `constant-time` and `zeroize`

With `constant-time` the computations on secrets run in constant time, as far as the checks of
this document go. Without it they may run in variable time and the crate claims nothing about
timing attacks: what remains is the security of the paper's proofs and, with `zeroize`, the
wiping of secrets. Where this section says that some code stays the same either way, it
describes the code, not a guarantee.

`zeroize` and `constant-time` are both on by default in the PCS (README, "Constant time"). The
crates of the UOV instantiation, quadric-uov (`uov`) and voleith, have both features too, with
`constant-time` off by default there, and the features govern the code of every instantiation.
The PCS forwards each to the two crates (`uov?/constant-time` and `voleith?/constant-time`, and
the same for `zeroize`, which also enables `shake/zeroize` and the wiping on drop of
side-channel-toolkit), and the crates depend on each other, on side-channel-toolkit and on
`shake` without their default features, so that `--no-default-features` turns both off
throughout and `--features constant-time` turns the measures on throughout. CI lints and tests
the UOV instantiation with `constant-time` on and with both off. The releases of Jali and
`ntru-trapdoor` that the PCS pins (0.5.0 and 0.2.2) have both features too, and the PCS forwards
each (`jali?/constant-time`, `ntru-trapdoor?/constant-time`, and the same for `zeroize` and for
`ctgrind`), with their default features off, Jali's `lnp` on and `simd` forwarded to both.

In the pairing-based code, `constant-time` selects the crate's regular Straus method for the
products and sums with secret scalars (`PrimeGroup::mul_ct` and `PrimeGroup::multi_scalar_mul`)
and sets Arm's DIT around them and around the pairing. Without it they take the variable-time
ones, a wNAF and the library's variable-time sum, as the verifiers' public sums do, which leave
copies of the scalars on the heap, where the constant-time ones wipe what they derive from them.
In the lattice instantiation it sets Arm's DIT around `Σ-vSIS` (key generation, `PrepareIssue`,
`BlindIssue`, `Unblind`, `Verify`), the evaluation of `Tag_LWR` and the calling thread's part of
every Jali proof (side-channel-toolkit's `dit`). The masked reductions and the comparisons in
constant time of that code cost nothing and stay (the section "The lattice instantiation").

In the UOV instantiation, `constant-time` holds the measures that cost time: Arm's DIT in the
guards of side-channel-toolkit's `dit`, the masked search for a pivot in the Gaussian elimination of signing, the comparison of two UOV
secret keys without an early exit, and the products of GF(2⁸) without lookup tables of the
portable path, that is, inputs shorter than sixteen bytes, the scaling of a pivot row, and every
product on targets with neither NEON nor SSSE3. Without it the guards do nothing, the elimination
adds the rows below a zero pivot only until the pivot is not zero (the same rows, so the same
solution), the keys compare with early exits, and the portable products read the 32-byte tables
at addresses given by the data. What costs nothing stays either way: the vector products, the
scalar product and the inverse, the comparisons of `usk`, `ρ`, the credential and the holder's
check (`subtle`), the provers' constant-time code and their check of the witness, and the
barriers on masks. `tests/ct_valgrind.rs` requires the feature.

`zeroize` holds the wiping that happens by itself. In the pairing-based and lattice code, the
drops of the secret types (the helper's and the holder's keys and secrets, `Ternary`, the
`Σ-vSIS` key, tape, pre-credential and credential, the rounding errors of `Tag_LWR`, the
provers' witnesses and states) and of the temporaries of their operations (`wipe::Secret`). In
the UOV instantiation, the drops of the UOV secret key, of `usk`,
`ρ`, the pre-credential and the credential, of the buffers of side-channel-toolkit's `wipe` (`Scratch`, and
`Secret`, which wraps the temporaries), of the secrets of a proof, the decommitments and the
prover's hashers and pool, of the buffers that `voleith` keeps for the next proof, the overwriting
of the stack after key generation, the expansion of a seed, signing and proving, and the SHAKE
sponges. Without it they stay in memory until the memory
is reused. Explicit calls of `zeroize`, the functions of `wipe` and the `Zeroizing` buffers
that the API returns (the encodings of secrets) wipe either way, so that no type and no signature
depends on the feature, only the marker trait `ZeroizeOnDrop`, which the secret types implement
with it alone.

What they cost, measured with criterion in three rounds that alternate the builds (rustc
1.100.0, 2026-11-27): with both off, signing takes 16 % less time on an AMD EPYC Milan (60.8
against 72.1 µs, on one core of a loaded server) and 24 % less on the M4 (21.3 against 28.2 µs),
which is the masked pivot search. On the EPYC the other operations change by −6 to +4 %, in both
directions (key generation took 4 % longer with the features off), which is the difference
between two builds rather than work that the features do. On the M4 the holder's check and key
generation took 4 to 6 % less time with the features off, and the proofs 15 to 23 % more, in a
run that kept the same order of builds in every round. A second run, with the order alternated,
was too noisy to read, and DIT alone costs 1.2 % of a membership proof (in one process, with DIT
set and cleared by hand), so the slower proofs are not explained.

## The compiled code of the UOV instantiation

A screening cannot see a branch that costs nothing on its machine, nor the code of a target it
does not run on. The assembly of `uov` and `voleith` was therefore read for AArch64
(`aarch64-apple-darwin`) and x86-64 (`x86_64-unknown-linux-gnu`, the baseline without AVX), with
rustc 1.100 (LLVM 23) and 1.95 (LLVM 22), at `opt-level = 3`, with one codegen unit and without
LTO: the scalar product and inverse, the tables of `MulTable`, the products and the scaling
without tables, the NEON product, the vinegar product, the Gaussian elimination (kept out of line
in a copy of the crate), signing, the product in GF(2¹²⁸) and the prover's witness bits. Every
conditional branch tests a length, a counter, an index against its bound, an allocation, a
run-time check that two rows do not overlap, or the singular result that the elimination returns
by design, and every load takes its address from a counter, an index or a length. Masks become
AND, `csel` or `cmov`. One exception was found and fixed: on x86-64, LLVM turned the mask of the
top bit of the scalar, in the SSE2 loop of the product without tables and in the scaling of a
pivot row, into a branch that skipped the last doubling, so that the time of a product depended
on bit 7 of a vinegar byte, of a factor or of the inverse of a pivot. AArch64 used `csel` there.
The masks now pass through `core::hint::black_box`, which costs nothing measurable, and neither
compiler emits the branch any more. This holds for these compilers and settings: another
compiler, LTO or other inlining can change the code, and the reading should be repeated with
them. The same reading of the later code (the wiping of `wipe`, the pool of the gadgets'
values) for x86-64 at `-C target-cpu=native` on an AMD EPYC Milan (Zen 3: AVX2, VAES,
VPCLMULQDQ) and for `aarch64-unknown-linux-gnu`, the generic Arm target of Linux, found the same:
no branch on a secret but the singular result, in `solve` only the run-time check that rows do
not overlap, and on Linux AArch64 the feature bits and the state of DIT in its guard. The vector
paths of x86-64 (SSSE3 and PCLMULQDQ), added later, were not read this way: Memcheck covers them
(below).

The code read is that of quadric-uov and voleith 0.1.0. The releases that the PCS pins after 0.2.0
(0.3.0 and 0.5.0) have more vector paths, AVX2, AVX-512 with GFNI, VPCLMULQDQ and the AES
instructions, and were not read again here. The checks of their own repositories cover them:
quadric-uov audits which instructions its operations apply to secrets, in thirty builds for x86
and six for AArch64 (its README, "Side channels"), and voleith reads the machine code of its
kernels with an assembly checker (its `docs/side-channels.md`). Memcheck ran on the binary of this
crate with these releases (below).

## The UOV instantiation under Valgrind

The reading above covers the functions read, the screening the operations timed. Memcheck, the
tool of Valgrind that tracks which bits of memory are defined, covers every instruction of a run:
told that the secrets are undefined, it reports each conditional branch and each memory address
that depends on them (the method of ctgrind and TIMECOP). Side-channel-toolkit's `ctgrind` holds
the hooks, which the feature `ctgrind` turns into Valgrind's client
requests on x86-64 and AArch64 and every other build into nothing. They take a mutable
reference: the hooks on shared references that this crate had until 2026-11-29 let the compiler
keep using a copy of a value made before the hook, and side-channel-toolkit's self-test showed
such hooks missing a branch on a value marked secret and reporting one on a value declassified
(rustc 1.100, x86-64), so a run of this check before then could miss a leak. `tests/ct_valgrind.rs` runs the UOV signature scheme alone (key
generation from a secret seed, signing, the public map at a secret point, the expansion of a
seed), `Tag_Hash`, and the protocol with each of the four variants (`Fast`, `Small`,
`FastDegree2` and `SmallDegree2`, or those that `CT_VALGRIND_VARIANTS` names): a helper, a root
user and its credential, an attestation request, an attestation, a newcomer's credential with
it, and a membership proof, and four refusals, of a tampered pre-credential by `unblind`, of a
tampered credential by `credential`, and of another user's credential by `verify_credential` and
by `prove`. Every random byte is secret, and so is each party's state, while each message is
made public as it is sent. The code marks public, on purpose, what it reveals anyway: a
singular linear system (signing then retries), the verdicts of the holder's check, of the tag
and of the commitment against a statement, and of the plain check of a witness, the Fiat–Shamir
challenges of a proof, the public key (its seed and `P3`), and the tags, which the protocol
sends as identifiers and in attestations.

On an AMD EPYC Milan (KVM, Ubuntu 24.04, Valgrind 3.22.0, rustc 1.100.0, release with line
tables, 2026-11-27), the first run reported one place, in `Protocol::unblind`: the early-exit
comparison of the user's identifier with the one in the issuance state, both tags. They are
public by design, and once the backend marked its tags public, the run reported no error, in
3.5 minutes for the 19 steps, at commit `b99a22d` as at the commits before it. The same holds for
a build for the server's own processor (`-C target-cpu=native`, with VAES, VPCLMULQDQ, SSE4a and
the SHA extensions turned off, which this Valgrind cannot decode). Two controls show that the run
would see a leak. With a branch on bit 7 of the scalar put into `swar::madd`, and a load from a
table at the scalar's index into `swar::scale`, it reported 775,178 errors from 15 places, all at
those two lines, 13 conditional jumps and 2 addresses. Removing only the barrier on the masks
made no error: the code that computes the masks into an array, as it does now, no longer
compiles to the branch that the earlier code had (the assembly shows none). Those runs, before
x86-64 had vector paths, checked the portable products of GF(2⁸) and GF(2¹²⁸). With the vector
paths (SSSE3 and PCLMULQDQ, which the run reports as detected under Valgrind), the four variants
and the refusals, the run on the same server reported no error either, in 5.8 minutes and
231 MB on one core (2026-11-27). Those runs used the earlier hooks on shared references, which
could miss a leak. With side-channel-toolkit's hooks on mutable references (2026-11-30, the same
server, Valgrind 3.22.0, rustc 1.100.0, the features `uov`, `constant-time` and `ctgrind`), the
run with the four variants, the refusals and the newcomer's pre-credential kept secret reported
no error again, in 5.7 minutes, and the control of a branch on bit 7 of the scalar put into
`gf256::madd` reported 3,327 errors from 4 places, all at that line. CI runs the check on every
change (the job `ct-valgrind`).

The releases that the PCS pins after 0.2.0 (quadric-uov 0.3.0, voleith 0.5.0) were checked in the
same way on 2026-12-26 (the same server, Valgrind 3.22.0, rustc 1.101.0), each variant in a
process of its own: no error, in 17 s for `Fast`, 42 s for `FastDegree2`, 69 s for `Small` and
256 s for `SmallDegree2`, nor in `curve` and `pairing` (with the two suppressions above). The test
now prints which code runs: AVX2 for GF(2⁸) and Keccak, PCLMULQDQ for GF(2¹²⁸) and AES-NI. Outside
Valgrind the same processor runs voleith's VPCLMULQDQ and VAES paths instead, which Valgrind
3.22.0 does not offer, as it does not AVX-512 and GFNI. This check says nothing about those paths,
here or in CI. As a control, the research crate (etairi/predicate-credential-system) with the same
releases and a branch on a bit of the key put into `h_tag` was reported at that line.

What Memcheck does not see: the time of an instruction whose latency depends on its operands
(the reason for DIT on Arm, and the next section), what the hooks mark public, which must be what
the protocol reveals, and the paths that the test does not run, among them the refusals that
involve no secret (a proof that does not verify, a malformed message) and the code of other
targets.

## Instructions whose time depends on their operands

Memcheck sees branches and addresses, not the time that an instruction takes for its operands.
Division is the integer instruction best known for that (the KyberSlash attacks on
implementations of Kyber exploited it), and Arm's list of the instructions whose timing DIT makes
independent of their data does not include it. The release binary of `tests/ct_valgrind.rs`,
which runs all four variants, was built for `aarch64-apple-darwin` and `x86_64-apple-darwin`
(rustc 1.100.0, with line tables) and scanned for every division (`udiv` and `sdiv`, `div` and
`idiv`), each resolved to its source lines through the inlined frames (2026-11-27). AArch64 has
49, all `udiv`, and x86-64 has 171. Those in the code of the PCS, `uov` and `voleith` (29 on
AArch64 and 34 on x86-64) divide a length by the parameter `m`: `chunks_exact(m)`, the number of
entries of a dot product and of those it reads in place (twice in each of its six kernels), and
the trip count of a loop. The others
are in the standard library's start-up, its symbolization of backtraces (after a panic) and its
formatting of `Duration`. The prover and the gadgets have none, as their divisions by constants
compile to shifts. Of the vector instructions, `TBL` and `PMULL` on AArch64 are on DIT's list.
On x86-64 the code sets no such mode, and relies on `PSHUFB` and `PCLMULQDQ` taking a time
independent of their data, as the vector-permute AES of Hamburg (CHES 2009) and the GHASH of
OpenSSL and BoringSSL do. After 0.2.0 it relies on the same of their wider forms and of the
instructions of AES-NI, VAES and GFNI. Intel describes such timing as independent of the data on
its processors from Ice Lake on only with DOIT mode enabled, which privileged software sets
(quadric-uov's README, "Side channels").

## The lattice instantiation

Most of the lattice instantiation's secret computations happen in Jali's prover and in
`ntru-trapdoor`'s `SampPre`. With the releases that the PCS pins, Jali 0.5.0 and `ntru-trapdoor`
0.2.2, and the feature `constant-time` (on by default here), both run in constant time as far as
checked, as their documentation states (each crate's docs/security.md): the samplers, the
rejection tests, the products with secret polynomials, the arithmetic, the witness mapping, and
the helper's key generation and the expansion of its key. Before them, the witness mapping of
Jali 0.4.0 branched on the witness in x86-64 code, found on 2026-11-30 (the section "The
lattice instantiation under Valgrind"), the conditional subtractions of its scalar NTT branched
on the coefficients of secret polynomials in builds for the generic AArch64 target, found by
Memcheck in Jali's CI on 2026-12-01 (Jali's `docs/security.md`), and `ntru-trapdoor` 0.2.0
generated keys with NTRUSolve on big integers and expanded them with division and square root
in `f64`, in variable time. Jali 0.4.2 fixed one more place, which the statements of this crate do
not reach: a prover chose between sums of 64 and of 128 bits by the largest value of the witness,
which could tell one bit of it where the approximate bound exceeds 2⁶³ divided by the number of
columns of the projection. The bounds of the parameter sets here are below 2³³.

What the crate's own code does, since 2026-11-27:

- **The holder's `Verify`** reduces the two halves of the preimage modulo $`q`$ by a Barrett
  reduction with masks before its products (`residues` in `src/pcreds/lattice/base.rs`), where
  `RqPoly::from_i32` of `ntru-trapdoor` 0.1.3 divided with `rem_euclid` by a modulus known only at
  run time (0.1.4 reduces with masks as well). A division takes a time that depends on its
  operands on many processors, and DIT does not cover it.
- **The witnesses go to Jali in $`[0, q)`$** (`int_poly` and `e_subring` in
  `src/pcreds/lattice/relations.rs`): Jali's `Poly::new` branches on the sign of each coefficient,
  so that it now takes the same path for every coefficient of a witness.
- **Comparisons in constant time** (`subtle`): of two `Ternary`, two elements of $`R_q`$
  (`Rq::ct_eq`), two tags (`LWRTag::ct_eq`), two pre-credentials, of the recomputed request with
  the stated one and of the recomputed tag with the stated one in the provers' checks of their
  witnesses, and the test of $`1`$ in `Verify`.
- **DIT** around the operations listed in the section above. DIT belongs to the thread that sets
  it, so a guard does not reach rayon's threads. With the feature `parallel`, Jali's parallel
  prover runs its attempts on the threads of the pool it runs in, so `relations::prove` runs
  each proof in side-channel-toolkit's `dit::pool` with the feature `constant-time`, a rayon pool
  as wide as the global one whose threads set DIT when they start and keep it (tested there). It does not cover
  division or the floating-point arithmetic of `SampPre`.
- **Wiping.** The rounding errors of `Tag_LWR` are returned in a box, so that moving them copies
  a pointer and leaves no copy on the stack. The encodings of the `Σ-vSIS` key, tape,
  pre-credential and credential come in buffers wiped on drop (inherent `to_bytes`, which takes
  precedence over the blanket `WireFormat::to_bytes`).

The screening of the lattice targets, the same day on the M4 (`cargo bench --bench dudect
--features lattice -- Sigma-vSIS`, default scale, both features on, load 4 to 9):

| target | secret | fixed | random | max \|t\| | leak |
|---|---|---|---|---|---|
| `Σ-vSIS` `BlindIssue`, one fixed key against a pool | trapdoor | 253.91 µs | 256.61 µs | 8.71 | the cache effect of a large expanded key (section "Method") |
| `Σ-vSIS` `BlindIssue`, 16 copies against 16 keys | trapdoor | 257.16 µs | 259.85 µs | 1.83 | none found |
| `Σ-vSIS` `BlindIssue`, the same key in both classes (control) | none | 225.27 µs | 227.63 µs | 2.02 | none found |
| `SampPre`, the key fixed, the target fixed or random | the target and its centres | 160.40 µs | 162.71 µs | 2.13 | none found |
| `Σ-vSIS` `PrepareIssue` | `usk`, `x_0` | 39.71 µs | 39.33 µs | 2.32 | none found |
| `Σ-vSIS` `Verify` by the holder, 16 copies of one credential against 16 | the preimage, `usk` | 93.10 µs | 92.40 µs | 1.39 | none found |

`BlindIssue` draws a fresh $`x_1`$, hence a fresh target of `SampPre`, in both of its classes, so
a time that depends on the target would average out in its rows: the `SampPre` row screens the
target itself. These are short screens on AArch64, where `SampPre` rounds with one instruction
each time. On x86-64 without SSE4.1, `ntru-trapdoor` 0.1.3 rounded through calls of the C
library, and its Bernoulli test branched on an exponent that depends on the centre (once in about
a thousand trials). 0.1.4 fixes both with the same outputs, as the x86-64 machine code shows (its
`tools/sampler_branches.py` checks for such calls). 0.2.0, which the PCS pins, makes `SampPre`
at the PCS set constant time (its sampler at version 2, `ntru-trapdoor`'s docs/security.md), so
its preimages and the credentials of `Σ-vSIS` are not those of 0.1.4.

What DIT costs on the lattice path, on the M4: the same proof made 15 times with the same
randomness, so with the same restarts, in builds with and without the feature `constant-time`,
three rounds that alternate them (load 5.6 to 8.7). The fastest of the 15 calls: a membership
proof took 334.9 to 346.0 ms with DIT and 331.2 to 335.3 ms without, an attestation 393.8 to
401.6 ms against 386.8 to 395.2 ms, so DIT costs about 1 to 3 % of a proof. The medians differ
by 1.6 to 17 %, more in the rounds under more load. The operations of `Σ-vSIS` and `Tag_LWR`
showed no difference beyond the noise in a criterion run (for example `Verify` 87.6 against
89.4 µs, `Tag_LWR` 9.58 against 9.62 µs).

The screening on x86-64, on the AMD EPYC Milan of the next section, with the local trees of
Jali 0.4.0 and `ntru-trapdoor` 0.2.0 before the fixes of the Valgrind runs below (`cargo bench --bench dudect --features lattice`, two rounds, both features
on, pinned to three cores of a host at load 92, 2026-11-28): every lattice target, `BlindIssue`
in its three forms, `SampPre`, `PrepareIssue`, the holder's `Verify` and `Tag_LWR`, gave a
largest $`|t|`$ between 0.99 and 2.34, no leak found. These screens take 1,500 to 5,000 samples
per class, so they would miss a small leak.

### The lattice instantiation under Valgrind

`tests/ct_valgrind.rs` runs the protocol with the lattice backend when `CT_VALGRIND_VARIANTS`
names `lattice` (the feature `lattice`), and CI runs it (job `ct-valgrind-lattice`). With the
features `ctgrind` of Jali and `ntru-trapdoor`, which they have since 0.4.1 and 0.2.1 and which the
feature `ctgrind` of the PCS selects, it reports nothing (the third and the fourth run below).
Jali 0.4.0 and `ntru-trapdoor` 0.2.0 marked nothing public, so Memcheck also reported every use of
a value that the protocol publishes but derives from secrets: the transcript and its challenges,
the commitments and the statements built from them, the encoding of a proof, the prover's own check
of its proof, and the helper's own copy of its public key. The reports had to be read.
Two runs on the EPYC Milan (Valgrind 3.22.0, rustc 1.100.0, line tables), 2026-11-28, with the
local trees of Jali 0.4.0 and `ntru-trapdoor` 0.2.0, the newcomer keeping its pre-credential
secret:

- **The first run** (2,906 places, 2,337 of them in the helper's key generation, which is
  variable time) found branches on secrets that the documentation of the two crates does not
  allow, all fixed since, with the same outputs. In Jali, the CRT reconstruction found the sign
  of every coefficient of a product, the products with secret polynomials included, by comparing
  its digits from the top until one differed, then selected the value by a branch, and the
  maxima that the prover takes of its witness and of its commitment randomness
  (`Poly::norm_infinity`, the toolbox's projections) compiled to branches. Two more places of
  Jali, reached here only with public values but reachable with secrets through its API (a
  witness mapped between rings of different moduli), were fixed with them: the reduction of a
  256-bit value, which skipped the remainder below the modulus, and the centred representatives
  of the wide arithmetic, which took their sign by a branch. A run of the samplers alone found
  two in `ntru-trapdoor`: the CRT's mask for a negative value compiled to a branch on x86-64, on
  the norm of `f` that `is_invertible` takes when a key is decoded, and the check of the leaves
  in `ExpandedKey::new` took their extremes by branches.
- **The second run** (2,858 places, 2,331 in key generation) has none of these. The other 527
  are, by reading each place: the decisions that the documentation allows (the samplers'
  outcomes and their rare ties and exact tests, the rejection tests, an attempt's norm checks);
  checks that every valid input passes the same way (overflows, ranges, the norms of a witness,
  the validity of an encoding, and their verdicts); values that the protocol publishes (above);
  values that an uncompressed proof would send (the low part of a commitment and the response
  to its randomness, in Jali's compression of commitments); and addresses that Memcheck holds
  undefined while the code walks vectors of public dimensions, after a selection of a result by
  a flag that every valid input sets the same way.
- **The third run** (2026-11-30, rustc 1.100.0), with the features `ctgrind` of Jali 0.4.1 and
  `ntru-trapdoor` 0.2.1 (their trees before the release), which mark public what their protocols
  reveal by design, and the marks of this crate (`ctgrind`: the request, which the
  requester sends, the tag of `Tag_LWR`, and the verdicts of its checks), went from 253 contexts
  to none in five rounds, and the four UOV variants stayed clean with the same code. One context
  was a branch on a secret that Jali's documentation does not allow: the greedy bits that its
  witness mapping writes for a block with an exact $`\ell_\infty`$ bound and for the lower bound
  of a squared norm took each bit by a branch on the remaining value, a coefficient of the
  witness, in the x86-64 code (on AArch64, rustc 1.100.1 compiles the same loop to `csel` and
  `cset`). The proofs of the PCS with Jali 0.4.0 on x86-64 had that branch. Jali 0.4.1 fixes it
  with the same outputs, and its own check reaches that loop. The others were
  values that the protocol publishes (the request, the tags, the statements built from them),
  verdicts of checks that every valid input passes the same way, which now run over every
  coefficient and reveal only their verdict (the bounds of `pack_signed`, the range of the
  coefficients of `RqPoly::from_coeffs` in `ntru-trapdoor`, the norms in `map_witness`), and
  shortcuts that every valid input takes (Jali's reduction below the modulus, whether a factor
  of `mul_ternary` is ternary, which its time reveals by design).
- **The fourth run** (2026-12-26, rustc 1.101.0, Valgrind 3.22.0), with Jali 0.5.0 and
  `ntru-trapdoor` 0.2.2, reported no error, in 8 minutes. Jali's AVX2 kernels, which it has since
  0.4.2, ran there. Its AVX-512 kernels did not, as Valgrind does not offer them. Two controls in
  the research crate, with the same releases, were reported at their lines: a branch on the
  operands put into Jali's product kernel (`mac`), on the witness of `π_iss`, and a branch on a
  coefficient of `usk` put into `Tag_LWR`.

In the runs of 2026-11-28, the UOV variants `small` and `fast` with the newcomer's pre-credential
kept secret reported no error.

What the audit of 2026-11-28 left, and what became of it on 2026-11-30:
- **`ntru-trapdoor`'s key generation and key expansion**: in constant time with the feature
  `constant-time` since 0.2.1. NTRUSolve computes on integers of a fixed number
  of words (fn-dsa-kgen's RNS arithmetic, with Babai's full quotient), with the same keys as the
  big-integer solver (102,000 keys of each parameter set compared), and division and square
  root by integer arithmetic, with the processor's results bit for bit. Key generation at
  `Params::PCS` takes about 66 ms instead of 6 ms on an Apple M4 (ntru-trapdoor's
  `docs/security.md`, "Key generation").
- **Annotations** for a clean lattice run: done. Jali and `ntru-trapdoor` have a feature
  `ctgrind` that marks public what their protocols reveal by design (the challenges, the
  decisions of rejection sampling, the verdicts of checks, the commitments and the accepted
  responses, the preimages and the public keys), each with its own check under Memcheck in CI,
  and this crate marks the requests, the tags and the verdicts of its checks. With them the
  variant `lattice` of `tests/ct_valgrind.rs` reports nothing (AMD EPYC, x86-64, rustc 1.100.0,
  2026-11-30), and CI runs it (job `ct-valgrind-lattice`).
- **Screening** of whole proofs with dudect (a proof takes a third of a second, so thousands of
  them take hours), and of other targets than x86-64 and AArch64, whose `f64` arithmetic the
  samplers' claims do not cover.

## Results before: arkworks 0.6

The same date and machine, commit `7c5c6a8` (arkworks 0.6 in the pairing-based code), on AC
power, load average 2.2 to 2.6, `DUDECT_SCALE=2`. The `bls12_381_plus` rows are version 0.8.18,
the reference the harness had then.

| target | secret | fixed | random | max \|t\| | verdict |
|---|---|---:|---:|---:|---|
| arkworks `G_1` scalar multiplication | scalar | 54.9 µs | 61.7 µs | 191 | leak |
| arkworks `G_2` scalar multiplication | scalar | 115.9 µs | 286.9 µs | 823 | leak |
| arkworks `F_r` inversion | element | 1.44 µs | 1.46 µs | 43 | leak |
| arkworks `F_r` multiplication (×256) | operand | 2.48 µs | 2.66 µs | 104 | leak |
| arkworks `F_q` multiplication (×256) | operand | 4.90 µs | 4.95 µs | 33 | leak |
| arkworks pairing, secret `G_1` input | point | 520.6 µs | 615.8 µs | 191 | leak |
| `bls12_381_plus` `G_1` scalar multiplication | scalar | 188.5 µs | 188.4 µs | 2.2 | none found |
| `bls12_381_plus` `G_2` scalar multiplication | scalar | 504.1 µs | 504.4 µs | 1.9 | none found |
| `bls12_381_plus` `F_r` inversion | element | 5.48 µs | 5.47 µs | 1.5 | none found |
| `bls12_381_plus` pairing, secret `G_1` input (n = 20,000) | point | 661.7 µs | 661.9 µs | 3.0 | none found |
| prototype: inversion by Fermat on arkworks | element | 5.24 µs | 5.35 µs | 69 | leak |
| prototype: fixed-window `G_1` multiplication on arkworks | scalar | 82.4 µs | 96.0 µs | 388 | leak |
| `Tag_DDH` evaluation | `usk` | 153.3 µs | 163.9 µs | 162 | leak |
| `Tag_DY` evaluation | `usk` | 58.3 µs | 67.0 µs | 220 | leak |
| `Σ-PS` `BlindIssue` | signing key | 217.0 µs | 224.9 µs | 71 | leak |
| `Σ-BBS` `BlindIssue`, key fixed or random | signing key | 96.7 µs | 96.7 µs | 0.7 | blind (above) |
| `Σ-BBS` `BlindIssue` core, `x + e` fixed or random | `x + e` | 58.5 µs | 67.0 µs | 273 | leak |
| `Σ-PS` `ReRand` | `(r, t)` | 176.2 µs | 196.2 µs | 215 | leak |
| attestation, `Σ-PS` with `Tag_DDH` | masks, `(r, t)` | 2.757 ms | 2.832 ms | 67 | leak |
| attestation, `Σ-BBS` with `Tag_DDH` | masks, `(r_1, r_2)` | 1.676 ms | 1.735 ms | 87 | leak |

The root cause was arkworks' field arithmetic itself: a multiplication in `F_r` or `F_q` took a
different time for a fixed operand than for random ones, so nothing built on arkworks' fields was
constant time. Two prototypes that never branch on the secret (an inversion by exponentiation over
the public exponent `p − 2`, and a `G_1` multiplication with a fixed 4-bit window, branch-free
table reads and the complete formulas of Renes, Costello and Batina, ePrint 2015/1060) leaked as
well. arkworks makes no constant-time claim.

## Where secrets drive arithmetic

| place | code | secret | primitive | who can time it |
|---|---|---|---|---|
| `Σ-PS` `BlindIssue` | `src/pcreds/pairing/base.rs`, `PS::blind_issue` | signing key `x`, nonce `u` | `g_1·u` and the multi-scalar multiplication `g_1·(xu) + C·u` | any requester, over the network, many times |
| `Σ-BBS` `BlindIssue` | `BBS::blind_issue` | signing key `x` | inversion of `x + e`, then a `G_1` multiplication | any requester, with `e` in each reply |
| `Σ-vSIS` `BlindIssue` | `src/pcreds/lattice/base.rs`, `VSIS::blind_issue` | the trapdoor | `ntru-trapdoor`'s `SampPre` | any requester |
| helper key generation and checks | `keygen`, `key_pair_matches` | `x`, `y` | `G_1` and `G_2` multiplications | local (rare, at key creation and on restore) |
| `Tag_DDH` | `src/kiprf/ddh.rs`, `eval` | `usk` | `G_1` multiplication | a requester through the attester's reply time, local code |
| `Tag_DY` | `src/kiprf/dy.rs`, `eval` | `usk` | inversion of `usk + x`, then a `G_1` multiplication | as above |
| `PrepareIssue`, `Unblind` | `prepare_issue`, `unblind` of each base | `usk`, `τ` | `G_1` multi-scalar multiplications and multiplications | local |
| `Verify` by the holder | `verify` of each base | `usk` (`Σ-PS`: `Ỹ·usk` in `G_2`) | `G_2` or `G_1` multiplication | local |
| `ReRand` | `rerand` of each base | `(r, t)`, `(r_1, r_2)`, the credential | `G_1` multiplications and multi-scalar multiplications | as for `Tag_DDH` |
| every proof's prover | `src/sigma/protocol.rs`, `commit`, and `relation.rs`, `eval_equation` and `gt_value` | the masks, and the witness in the prover's check of it | a multi-scalar multiplication per equation, and for `Σ-PS` a pairing of `mask·σ'_1` | as for `Tag_DDH` |
| `Tag_LWR` | `src/kiprf/lwr.rs` | `usk` | products and rounding in `R_q` | as for `Tag_DDH` |
| Jali's prover | `jali` | witness and masks | not screened (seconds per proof, rejection sampling by design) | as for `Tag_DDH` |
| `Σ-UOV` `BlindIssue` (feature `uov`) | `src/pcreds/uov/base.rs`, `SigmaUov::blind_issue`, then `uov::SecretKey::sign` | the UOV secret key (`O`, `S`, the seed) and the vinegar vectors | SHAKE256, products in GF(2⁸) (on vectors, lookups in registers, NEON's `TBL` or x86-64's `PSHUFB`, or GFNI's instructions, otherwise without tables, with masks behind an optimization barrier), Gaussian elimination without secret branches, a retry exactly when a system is singular | any requester |
| `Σ-UOV` key generation and the decoding of its signing key | `SigmaUov::keygen`, `UovSigningKey` decoding (`uov::SecretKey::from_seed`) | the seed, `O` | as above | local |
| `Tag_Hash`, `H_com` | `src/kiprf/hash.rs`, `h_tag`, and `src/pcreds/uov/base.rs`, `h_com` | `usk`, `ρ` | SHAKE256 (Keccak, without tables) | as for `Tag_DDH` |
| `Verify` and `Unblind` of `Σ-UOV` | `SigmaUov::verify`, `SigmaUov::unblind` | `usk`, `ρ`, the credential | SHAKE256 and the public map at the credential (the same products), compared with the target in constant time | local |
| the UOV backend's provers | `voleith::proof::prove`, `voleith::cs::ProverEval` | the witness | the check of the witness (every constraint, the first violated one found without a branch), Keccak for the committed states, the masked witness (XOR), products in GF(2¹²⁸) (PMULL on AArch64, PCLMULQDQ on x86-64, a portable carry-less multiplication elsewhere), and the values of the witness bits, built without branches | as for `Tag_DDH` |

On AArch64 processors with FEAT_DIT, the operations of the UOV rows run with DIT set
(side-channel-toolkit's `dit`).

Verification works on public data: it recomputes the commitments of the proofs with the
variable-time multi-scalar multiplication (`PrimeGroup::multi_scalar_mul_vartime`, wNAF for a
single term), the only variable-time arithmetic of the pairing-based code, which only
`LinearRelation::recompute_commitment` (the verifier, and the simulator, whose values are all
public) and `LinearEquation::image_value` (the public constants of a statement) call. Hashing to
the curve takes public inputs. The prover avoids value-dependent shortcuts of its own (every term
of a secret sum enters the constant-time multi-scalar multiplication whatever its value, and only
public image coefficients of `0` and `±1` skip it), and the few branches of the crate on
secret-derived values
reveal events of probability about `1/p` only (an inversion of zero, a zero draw, a rejected
sample of `ScalarField::uniform`).

## What the move cost, and what is left

- **Speed.** A single scalar multiplication of `bls12_381_plus` is double-and-add-always, without
  the GLV endomorphism: measured on its own, a constant-time `G_1` multiplication costs about 3.1
  times arkworks' variable-time one, a `G_2` multiplication 1.8 times, an inversion 3.7 times and
  a pairing 1.1 times. Its multi-scalar multiplication `sum_of_products`, which the crate used
  for every sum of two products or more until the regular Straus method replaced both (above), is on par with arkworks' variable-time one (0.93 to 1.11
  times for two to six terms in `G_1`) and 2.5 to 3.8 times faster than one multiplication per
  term. In the protocol benchmark (`benches/pcreds.rs`, with arkworks, the port with one
  multiplication per term and the code with the multi-scalar multiplication interleaved in one
  session, the median of three rounds, 2026-11-24), the 32 cells of the paper's running-time
  table take 1.2 to 2.7 times their time on arkworks, against 1.4 to 3.5 times with one
  multiplication per term: an attestation 1.5 to 1.6 times, the recipient's check 1.3 to 1.5
  times, the helper's check of a request 1.2 to 1.4 times, a membership proof and its check 1.3
  to 1.4 times, unblinding 1.3 to 1.6 times, `request` 1.9 to 2.3 times and `BlindIssue` 1.9 to
  2.7 times. What remained was mostly single multiplications with a secret scalar, which
  `sum_of_products` handed to the double-and-add, and which `mul_ct` now takes 0.56 to 0.58 times
  as long: the tags' evaluation and the clauses of their
  proofs, `g_1·u` in the `BlindIssue` of `Σ-PS`, the multiplication by `1/(x + e)` in that of
  `Σ-BBS`, the first component of a show, and the prover's check of its witness
  (`is_satisfied_by`), which evaluates each relation once more before every proof.
- **Verification** recomputes the commitments of the proofs with the variable-time multi-scalar
  multiplication (wNAF for a single term). The rest of its cost is the pairings (1.1 times
  arkworks) and the hash to the curve (1.9 times).
- **Secret digits in memory.** With `zeroize`, the regular Straus method wipes the recoded digits
  of the scalars, its tables and the selected entry before it returns. Without `constant-time`,
  the variable-time multiplications copy the scalars into heap buffers that they do not wipe, even
  with `zeroize`: `group`'s wNAF keeps the wNAF form of a single product's scalar, and
  `sum_of_products_vartime` the pairs of scalars and points and their signed digits (module
  `curve`).
- **Jali's prover and `ntru-trapdoor`** run in constant time as far as checked with the feature
  `constant-time` since Jali 0.4.1 and `ntru-trapdoor` 0.2.1, the helper's key generation and the
  expansion of its key included. Jali 0.4.0 branched on secrets in the bits of its witness
  mapping on x86-64 and in its scalar NTT in generic AArch64 builds, and `ntru-trapdoor` 0.2.0
  generated and expanded keys in variable time (the sections "The lattice instantiation" and
  "The lattice instantiation under Valgrind"). Without the feature they run in variable time.
- **The UOV backend** (feature `uov`) passes the screening on AArch64 (above), once the cache
  effect of its large keys is controlled, and its compiled code has no secret-dependent branch or
  address on AArch64 and x86-64 (above). The release 0.2.0 said that `uov` had no
  secret-dependent memory address on AArch64, which was wrong: the scaling of a pivot row in the
  Gaussian elimination, the products of fewer than sixteen bytes, and the whole portable path read
  32-byte tables in memory at addresses given by secret bytes. They now multiply without tables,
  eight bytes at a time, at about 1 % of the signing time on the M4 (the portable product takes
  about 1.4 times as long as the table lookups did). Secrets compare without an early exit
  (`subtle`): the UOV secret key, `usk`, `ρ`, the credential, the holder's check `P(s) = t` and
  the provers' checks of their statements. Their temporaries are wiped on drop: the sponges that
  absorb them, the linear system of signing, the tables of the vinegar vector and of `O`, the
  mask `u` of a proof with its tags, masks and unmasked coefficients, and the inputs and states of
  the hashes in a witness. The wiping costs about 7 % of the time of signing, 4 to 6 % of key
  generation and of the decoding of a signing key, and 8 ns (about 6 %) on each hash of `usk`,
  and nothing measurable on a proof. What remains: signing reveals how many vinegar vectors it
  tried, as the UOV reference does. Key generation, the expansion of a secret seed, signing, the
  comparison of secret keys, the provers, `Tag_Hash`, `H_com`, the holder's check of a
  credential and the witness builder run with Arm's DIT set where the processor has it
  (side-channel-toolkit's `dit`), under which Arm requires the time of every instruction they use, `TBL` and
  `PMULL` included, not to depend on its data. A guard costs 31 ns on the M4 and a nested one
  1 ns: about 36 ns more on each hash of `usk`, and nothing measurable elsewhere (alternating
  runs on 2026-11-27, with other work on the machine, within −5 to +3 % for signing, the checks
  and the proofs). DIT weakens the effects of the processor on the scalar product and the
  inverse but does not remove them (above), and the scaling of an all-zero row still flags with
  it (|t| = 5.8 against 0xff). The documentation of 0.2.0 also said that the prover's check of
  the witness returned at the first violated constraint, which was wrong: it evaluated every
  constraint, but recorded the first failure behind a branch on its value. It now finds it
  without one.
  The portable path was screened as compiled for AArch64 and read as compiled for x86-64, but not
  timed on an x86-64 processor (since done, below). The values that the gadgets compute along the
  way, a vector of the 1600 bits of a Keccak state per round, and copies on the stack are not
  wiped (since done, below).
- **The UOV backend in 0.2.2.** The secrets are wiped eight bytes at a time where `zeroize`
  writes one and sixteen per multiplication table (side-channel-toolkit's `wipe`), and more of them: the tables and
  partial sums of the public map at a secret point, the leaves' expansions of the VOLE
  commitment, which add up to the mask `u`, in slots reused per round, the gadgets' vectors of
  values, in a pool that the prover's evaluator wipes when a pass ends, the pre-credential, which
  holds the credential's `s`, and the inputs of the hashes in a witness, now allocated at their
  final length, so that no reallocation leaves a copy. Key generation, the expansion of a seed
  and signing then overwrite 8 KiB of stack below their frames, and a proof 16 KiB, where the
  key schedules of the PRGs and other copies of secrets that no type owns stayed: about 1.5 to 2
  times what each uses (at most 4.3 KiB and 11 KiB on x86-64 Linux and AArch64 macOS, measured
  as the longest chain of frames of 1 KiB under which each still runs in a thread of 256 KiB).
  Against 0.2.1, signing takes 10 % less time, key generation 12 % and the expansion of a seed
  14 %, the public map at a secret point the same, and the proofs the same within ±5 % (one
  process alternating the two versions for the first, alternating criterion runs for the
  proofs, on the M4). The Gaussian elimination works on a plain slice of its wiped buffer:
  through the buffer's `DerefMut` in its loops, signing had taken 8 % longer. Memcheck finds no
  branch and no address on a secret (above). What remains: copies of secrets in registers, in the
  frames above the wiped stack and in other crates' memory, and signing's retry.
- **x86-64.** GF(2⁸) products use SSSE3 (`PSHUFB`, two lookups in registers per sixteen bytes,
  by the low and the high nibble, as NEON's `TBL`) and GF(2¹²⁸) products PCLMULQDQ (as PMULL),
  both detected at run time, as the baseline target has neither, with the portable code as the
  fallback. On the EPYC (one core of a loaded server, criterion, three rounds alternating with
  the code before them, 2026-11-27), key generation takes 4.4 ms instead of 25.9, signing 72 µs
  instead of 445, the holder's check 24 µs instead of 528, the decoding of a signing key 3.0 ms
  instead of 18.3, an attestation 66 ms instead of 413 and a membership proof 45 ms instead of
  280, from 6 to 22 times less. Both paths are tested against the portable ones and pass the
  known answers of UOV and the vectors of faest-rs, natively on the EPYC and as x86-64 code
  under Rosetta 2 on the M4, and Memcheck finds no read outside its inputs in the tests of `uov`
  and `voleith` on the EPYC. dudect on the EPYC finds no dependence on a secret in the 50
  targets of the UOV instantiation and its field arithmetic (scale 2, the largest |t| 4.23, for
  the holder's check, under the threshold of 4.5). At scale 8 the holder's check flagged in 8 of
  10 runs (|t| from 5.3 to 40, with the sign of the difference changing between runs), and so
  did, in 3 of 9 runs, a control with the same credential in both classes, which must pass: on
  that loaded server, at that scale, noise reaches the threshold. A variant that keeps the
  fixed credential but spreads it over 64 copies, so that both classes read from 64 places,
  flagged as often as the control (3 of 9), but its fixed class was the slower in 8 of the 9
  runs, by about 30 ns in 23 µs. A dependence on the values of the credential would explain
  that, for instance through a clock frequency that depends on the data (the Hertzbleed
  attacks), and so would chance. On 2026-11-30 the same server, still loaded (no quiet machine was
  free), screened the holder's check again with the feature `constant-time`, on one idle core, at
  scale 8, with the time and the cycles of the same calls (`DUDECT_CYCLES=1`: the processor's count
  of the thread's cycles in user space, which does not run while the thread waits and does not
  follow the clock frequency). In cycles the designs by index flagged often, their control included
  (16 of 40 runs for the same credential read from two arrays of copies), so the cycles see where an
  input lies, beyond its value. A design by value, where each call checks its own copy, made the
  same way in both classes, leaves only the values of the credential different. In 100 runs it never
  flagged, in time or in cycles, and neither did its control: the fixed class was the slower by 1.2
  cycles in 70,300 (95 %: -0.4 to +2.9) and by 0.1 ns in 25 µs (95 %: -5.1 to +5.3), and in the
  control by 1.6 cycles and 3.0 ns. The sign of the 64-copy variant did not repeat (the fixed class
  the slower in 20 of 40 runs, in time). A dependence on the values through the clock frequency
  would show in the time, and none does, down to about 5 ns. So the earlier flags came from the
  design and the noise, as far as this screen sees (`DUDECT_CYCLES=1 DUDECT_SCALE=8 cargo bench
  --bench dudect --features uov,constant-time -- "by value"`, as root for the counter).
- **Corrections to 0.2.1.** One statement of 0.2.1 was wrong, and a defect shipped in 0.2.0
  and 0.2.1. The documentation said that DIT cost nothing measurable beyond its guard (31 ns).
  It did cost: measured in one process, with DIT set and cleared by hand around alternating
  batches, the public map at a secret point (the holder's check `P(s) = t`, in `Verify` and
  `Unblind`) took 24.0 µs with DIT and 10.9 µs without on the M4, and signing 28.0 and 23.9 µs
  (both with the masked pivot search off, 2026-11-27). The cause was the vector dot product.
  Its number of vectors was a run-time value, so LLVM kept the six accumulators on the stack,
  and every entry stored and reloaded them. That chain through memory took 2.4 times as long
  with DIT set, while `TBL` and the products alone, the reading of a large buffer, the scalar
  arithmetic and the wiping took the same time with DIT as without it, each measured alone.
  With the number of vectors a constant (`dot_entries_in::<V>`), the accumulators stay in
  registers, and the public map takes 8.6 µs and signing 22.0 µs, with DIT as without it. The
  defect: the same dot product read up to 14 bytes past its entries when they were shorter
  than 15 bytes, as its safety argument assumed m ≥ 15 without saying so. No parameter set has
  such entries (m is 45, 72 or 96), but the tests did, and AddressSanitizer reported the read.
  Entries whose loads would leave the slice are now read from a padded copy, on NEON and SSSE3
  alike, and the tests of `uov` and `voleith` and the UOV tests of the PCS run clean under
  AddressSanitizer (`-Zsanitizer=address`, `aarch64-apple-darwin`).
- **The release 0.3.0** of the research crate (etairi/predicate-credential-system). The feature
  `constant-time` is off by default there, since it costs time. This crate turns it on by default
  (README, "Constant time"): a build without the default features runs in variable time unless
  it names the feature. The lattice instantiation moves to
  Jali 0.4.0 and `ntru-trapdoor` 0.2.0, whose SampPre has new outputs, and the digest of its `pp`
  changes with Jali's version. The hooks of the Valgrind check are side-channel-toolkit's, on
  mutable references, behind the feature `ctgrind` instead of `--cfg ct_valgrind`, and the check
  with them reports no error ("The UOV instantiation under Valgrind").
- **After 0.2.0** the dependencies move to Jali 0.5.0, `ntru-trapdoor` 0.2.2, quadric-uov 0.3.0,
  voleith 0.5.0 and side-channel-toolkit 0.2.7. A seeded run gives the keys, credentials and
  proofs of 0.2.0 in every instantiation, but the digest of the lattice `pp` changes with Jali's
  version, and what depends on it. With the feature `constant-time`, Jali fixed in 0.4.2 a choice
  of its prover that could tell one bit of the witness, for statements whose approximate bound is
  far above those of this crate, so no proof of this crate had that leak. With `zeroize`,
  `ntru-trapdoor` wipes every heap block of its key generation, where copies of the secret key
  were left before. The new vector code ran under Memcheck as far as Valgrind offers it (above).
  The timing screening on the AMD EPYC found no new flag (the section "The screening after
  0.2.0").
- **Platforms.** The screening ran on two machines, an Apple M4 and an x86-64 AMD EPYC Milan, which
  also ran the check under Valgrind, each time with one compiler and build.
  The x86-64 paths also ran as x86-64 code under Rosetta 2 on the M4, which tests what they
  compute, not how long they take.

## Limits of this screening

It is statistical, on two machines, each time with one compiler and build. On
a loaded machine and at large sample sizes, the noise reaches the threshold by itself (the
control with the same input in both classes flagged in 3 of 9 runs on the EPYC at scale 8), so
that a flag there is a question, not a finding, until it repeats on a quiet machine or in a
design by value. In cycles, where an input lies is enough: a control whose classes read the same
values from different places flagged in 16 of 40 runs. It measures whole operations and, for UOV,
the field arithmetic, not cache or branch-predictor state that another process could observe
directly. A pass at n measurements does
not exclude a smaller effect. Each change should be screened again, ideally on the deployment
platforms too, and code that relies on constant-time instructions should be checked against the
processors' rules for data-independent timing (on Arm, the DIT setting). `bls12_381_plus` itself
"has not been reviewed or audited" by its own statement.
