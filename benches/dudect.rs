//! Constant-time screening with the method of dudect (Reparaz, Balasch and Verbauwhede, "Dude,
//! is my code constant time?", DATE 2017, <https://github.com/oreparaz/dudect>).
//!
//! For each target, the secret input of an operation is either FIXED (class 0) or drawn at
//! RANDOM for every call (class 1), the two classes interleaved in a random order. Welch's t-test
//! compares the two timing distributions, on the raw timings and on the timings below each of 20
//! percentiles of a warm-up run (dudect's cropping, against the long tail of interrupts). A
//! statistic beyond 4.5 in absolute value says that the running time depends on the secret
//! ("leak"), beyond 10 that it certainly does. Below 4.5 no dependence was found at this number
//! of measurements, which is evidence, not proof, of constant time.
//!
//! The targets, in three groups:
//!
//! * **curve**: the primitives of `bls12_381_plus` (module `curve`) that the crate calls with
//!   secrets: scalar multiplication in `G_1` and `G_2` (the library's `*` and the crate's
//!   `PrimeGroup::mul_ct`, the regular Straus method, which the crate uses for secrets), the
//!   multi-scalar multiplication `PrimeGroup::multi_scalar_mul` (two and four terms in `G_1`, two
//!   in `G_2`, with fixed sparse, fixed dense and random scalars), inversion and
//!   multiplication of scalars, and a pairing with a secret `G_1` input. Before the crate moved
//!   from arkworks to `bls12_381_plus`, this group also measured arkworks' primitives, which leak
//!   (`docs/constant-time.md`).
//! * **protocol**: the operations of the crate with secret inputs: `Tag_DDH` and `Tag_DY`
//!   evaluation (`usk`), `BlindIssue` of `Σ-PS` and `Σ-BBS` (the helper's signing key, on the
//!   server), `PrepareIssue` of both (`usk` and `τ`), `ReRand` of both (the show randomness) and
//!   the attester's proof at both bases (the masks and the show randomness, through the RNG).
//!   For `Σ-BBS`, a fixed against a random
//!   key cannot show the leak, since the public `e` makes `x + e` uniform in both classes, so
//!   the core `C^{1/(x+e)}` is screened with `x + e` itself fixed or random.
//! * **lattice** (with `--features lattice`): `BlindIssue` of `Σ-vSIS` (the trapdoor, through
//!   `ntru-trapdoor`'s `SampPre`) and `Tag_LWR` evaluation (`usk`). An expanded key is large, so a
//!   fixed key used in half the calls stays in the cache where pooled keys do not: the control
//!   rotates through 16 copies of the fixed key, and a second one puts the same key in both
//!   classes, a test that must pass. `BlindIssue` draws a fresh $`x_1`$, hence a fresh target of
//!   `SampPre`, in both classes, so a time that depends on the target averages out there:
//!   `SampPre` itself is screened with the key fixed and the target fixed or random. Then
//!   `PrepareIssue` (`usk`, `x_0`) and the holder's `Verify` (the preimage and `usk`, which it
//!   reduces modulo $`q`$ and multiplies), over 16 credentials against 16 copies of one.
//! * **uov** (with `--features uov`): `BlindIssue` of `Σ-UOV` (the signing key, with the same two
//!   controls as `Σ-vSIS`, as an expanded key is about 278 KB), `Tag_Hash` evaluation and
//!   `PrepareIssue` (`usk`, `ρ`), the holder's check of a credential (by index into the
//!   credentials, through 64 copies of the fixed one, and by value, each call on its own copy made
//!   the same way in both classes, each design with a control that must pass), and the four provers
//!   with their witnesses: an attestation (`usk` and the credential), an attestation request
//!   (`usk`), a credential request (`usk`, with a fresh `ρ`) and a membership proof (`usk` and the
//!   credential), fresh coins in both classes.
//! * **GF(2⁸)** (with `--features uov`): the field arithmetic of `uov`, each primitive in four
//!   tests that tell a dependence on the value of a secret from one on its history
//!   (`field_screen`), among them the portable vector products (the path of targets with neither
//!   NEON nor SSSE3, and of products shorter than 16 bytes), and the vector products of this
//!   target.
//!
//! ```text
//! cargo bench --bench dudect [--features lattice,uov] [-- FILTER]
//! DUDECT_DIT=1 cargo bench --bench dudect --features uov -- "GF(2^8)"   # with Arm's DIT set
//! DUDECT_SCALE=4 cargo bench --bench dudect   # four times the measurements
//! DUDECT_CYCLES=1 cargo bench --bench dudect --features uov -- "Sigma-UOV Verify"   # and cycles
//! ```
//!
//! On Linux, `DUDECT_CYCLES=1` also screens the cycles that the thread spends in user space in
//! the same calls (the processor's counter, read outside the timed window), with crops of their
//! own: the count does not run while the thread waits and does not follow the clock frequency, so
//! that a dependence in cycles can be told from one in frequency or from the load of a shared
//! machine. It needs the right to count (`kernel.perf_event_paranoid` at most 2, `CAP_PERFMON`
//! or root).
//!
//! Timings come from `std::time::Instant`, whose resolution is about 42 ns on Apple silicon, so
//! fast operations are repeated in batches. The inputs are prepared in blocks ahead of the timed
//! calls (`screen`), and the pairing has a control with the same point in both classes. Run it
//! on a quiet machine on AC power: noise makes leaks harder to see but does not make a
//! constant-time target fail, since both classes share it.

use std::{hint::black_box, time::Instant};

use predicate_credential_system::{
    curve::{
        Bls12_381, G1Affine, G1Projective, G2Affine, G2Projective, Pairing, PrimeGroup,
        Scalar as Fr, ScalarField,
    },
    hash::bls12_381::G1Hasher,
    kiprf::{DDH, DY, KIPRF, ProtocolTag},
    pcreds::{
        Decision, Policy, Protocol, Reply,
        pairing::{BBS, Base, PS, PairingBackend},
    },
};
use rand::{Rng, SeedableRng, rngs::StdRng};

type G1 = G1Projective;

// ---------------------------------------------------------------------------------------------
// The statistics
// ---------------------------------------------------------------------------------------------

/// Running mean and variance (Welford).
#[derive(Clone, Copy, Default)]
struct Welford {
    n: f64,
    mean: f64,
    m2: f64,
}

impl Welford {
    fn push(&mut self, x: f64) {
        self.n += 1.0;
        let d = x - self.mean;
        self.mean += d / self.n;
        self.m2 += d * (x - self.mean);
    }

    fn var(&self) -> f64 {
        if self.n > 1.0 {
            self.m2 / (self.n - 1.0)
        } else {
            0.0
        }
    }
}

fn welch_t(a: &Welford, b: &Welford) -> f64 {
    let se = (a.var() / a.n + b.var() / b.n).sqrt();
    if se == 0.0 {
        0.0
    } else {
        (a.mean - b.mean) / se
    }
}

/// Whether every target runs with DIT set (`DUDECT_DIT=1`).
fn dit_note() -> &'static str {
    #[cfg(feature = "uov")]
    if side_channel_toolkit::dit::is_supported() && side_channel_toolkit::dit::is_enabled() {
        return ", DIT set";
    }
    ""
}

/// The scale of the measurement counts (`DUDECT_SCALE`, default 1).
fn scale() -> f64 {
    std::env::var("DUDECT_SCALE")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(1.0)
}

/// Whether the cycles are screened too (`DUDECT_CYCLES=1`, Linux).
fn cycles_on() -> bool {
    std::env::var("DUDECT_CYCLES").as_deref() == Ok("1")
}

fn selected(name: &str) -> bool {
    match std::env::args().skip(1).find(|a| !a.starts_with('-')) {
        Some(filter) => name.contains(&filter),
        None => true,
    }
}

/// The cycles that the calling thread spends in user space, from the processor's counter
/// (`perf_event_open`, `PERF_COUNT_HW_CPU_CYCLES` without the kernel and the hypervisor). The
/// count does not run while the thread waits, and a change of the clock frequency does not
/// change it, so that a dependence in cycles can be told from one in frequency or from the load
/// of a shared machine. Opening it needs the right to count: `kernel.perf_event_paranoid` at most
/// 2, `CAP_PERFMON` or root.
#[cfg(target_os = "linux")]
struct Cycles(std::fs::File);

#[cfg(target_os = "linux")]
impl Cycles {
    fn open() -> Option<Self> {
        use std::os::fd::FromRawFd;
        if !cycles_on() {
            return None;
        }
        // `struct perf_event_attr` up to `config1` (`PERF_ATTR_SIZE_VER0`, 64 bytes)
        #[repr(C)]
        struct Attr {
            kind: u32,
            size: u32,
            config: u64,
            sample_period: u64,
            sample_type: u64,
            read_format: u64,
            flags: u64,
            wakeup_events: u32,
            bp_type: u32,
            config1: u64,
        }
        let attr = Attr {
            kind: 0, // PERF_TYPE_HARDWARE
            size: 64,
            config: 0, // PERF_COUNT_HW_CPU_CYCLES
            sample_period: 0,
            sample_type: 0,
            read_format: 0,
            flags: (1 << 5) | (1 << 6), // exclude_kernel, exclude_hv
            wakeup_events: 0,
            bp_type: 0,
            config1: 0,
        };
        // SAFETY: `attr` is a valid `perf_event_attr` of the size it states, and the call counts
        // the calling thread (pid 0) on any CPU (-1), in no group (-1), without flags.
        let fd = unsafe {
            libc::syscall(
                libc::SYS_perf_event_open,
                &attr as *const Attr,
                0 as libc::pid_t,
                -1 as libc::c_int,
                -1 as libc::c_int,
                0 as libc::c_ulong,
            )
        };
        assert!(
            fd >= 0,
            "DUDECT_CYCLES=1: perf_event_open failed: {}",
            std::io::Error::last_os_error()
        );
        // SAFETY: the descriptor was just opened and nothing else owns it.
        Some(Cycles(unsafe { std::fs::File::from_raw_fd(fd as i32) }))
    }

    fn read(&mut self) -> f64 {
        use std::io::Read;
        let mut count = [0u8; 8];
        self.0
            .read_exact(&mut count)
            .expect("reading the cycle counter");
        u64::from_ne_bytes(count) as f64
    }
}

#[cfg(not(target_os = "linux"))]
struct Cycles;

#[cfg(not(target_os = "linux"))]
impl Cycles {
    fn open() -> Option<Self> {
        assert!(!cycles_on(), "DUDECT_CYCLES=1 needs Linux");
        None
    }

    fn read(&mut self) -> f64 {
        0.0
    }
}

/// Inputs are prepared in blocks of this many measurements before any of them is timed.
const BLOCK: usize = 64;

/// The tests of one metric: the raw test and those cropped below 20 percentiles of a warm-up run
/// (dudect's cropping).
struct Tests(Vec<(f64, [Welford; 2])>);

impl Tests {
    fn new(mut warm: Vec<f64>) -> Self {
        warm.sort_by(f64::total_cmp);
        let mut tests = vec![(f64::INFINITY, [Welford::default(); 2])];
        for i in 0..20 {
            let p = 1.0 - 0.5f64.powf(10.0 * (i as f64 + 1.0) / 20.0);
            let index = ((warm.len() as f64 - 1.0) * p) as usize;
            tests.push((warm[index], [Welford::default(); 2]));
        }
        Tests(tests)
    }

    fn push(&mut self, class: usize, x: f64) {
        for (threshold, stats) in &mut self.0 {
            if x < *threshold {
                stats[class].push(x);
            }
        }
    }

    /// Prints one line: the measurements per class, the mean per call of each class, the largest
    /// |t| over the raw and the cropped tests, and the verdict. With `DUDECT_CYCLES=1`, a second
    /// line gives the signed statistics (positive: the fixed class is the slower).
    fn report(&self, name: &str, batch: usize, fmt: impl Fn(f64) -> String) {
        let raw = self.0[0].1;
        let (mut worst, mut at) = (0.0f64, "raw".to_string());
        for (k, (_, stats)) in self.0.iter().enumerate() {
            if stats[0].n < 50.0 || stats[1].n < 50.0 {
                continue;
            }
            let t = welch_t(&stats[0], &stats[1]);
            if t.abs() > worst.abs() {
                worst = t;
                at = if k == 0 {
                    "raw".to_string()
                } else {
                    format!("crop {k}")
                };
            }
        }
        let verdict = if worst.abs() > 10.0 {
            "LEAK (certain)"
        } else if worst.abs() > 4.5 {
            "LEAK"
        } else {
            "no leak found"
        };
        let per = |w: &Welford| w.mean / batch as f64;
        println!(
            "{name:<46} n {:>6}/{:<6} fixed {:>11} random {:>11}  max |t| {:>7.2} ({at:<7})  {verdict}",
            raw[0].n,
            raw[1].n,
            fmt(per(&raw[0])),
            fmt(per(&raw[1])),
            worst.abs(),
        );
        if cycles_on() {
            println!(
                "    signed: raw t {:+.2}, largest {:+.2} ({at}), fixed minus random {:+.3} per call",
                welch_t(&raw[0], &raw[1]),
                worst,
                per(&raw[0]) - per(&raw[1]),
            );
        }
    }
}

fn fmt_ns(ns: f64) -> String {
    if ns >= 1e6 {
        format!("{:.3} ms", ns / 1e6)
    } else if ns >= 1e3 {
        format!("{:.2} µs", ns / 1e3)
    } else {
        format!("{ns:.1} ns")
    }
}

/// Screens one target. `prepare(class, rng)` builds the input of one call outside the timing
/// (class 0: the fixed secret, class 1: a random one), `op` runs the operation `batch` times on
/// it. Prints one line: the measurements per class, the mean time per call of each class, the
/// largest |t| over the raw and the cropped tests, and the verdict. With `DUDECT_CYCLES=1` the
/// cycles of the same calls are screened too, with crops of their own, on a second line.
///
/// The inputs of [`BLOCK`] measurements, with their classes, are prepared before the first of
/// them is timed, and every block opens with one untimed call on an input of its own, so that
/// each timed call follows a call of the same operation and never the preparation of its own
/// input. Preparing each input right before its call let the preparation's work, which can
/// differ between the classes, change the time of the call (`docs/constant-time.md`, "Method").
fn screen<I>(
    name: &str,
    measurements: usize,
    batch: usize,
    mut prepare: impl FnMut(usize, &mut StdRng) -> I,
    mut op: impl FnMut(&mut I),
) {
    if !selected(name) {
        return;
    }
    let n = ((measurements as f64) * scale()).max(200.0) as usize;
    let mut rng = StdRng::seed_from_u64(name.bytes().fold(0x00d0_dec7_u64, |h, b| {
        h.wrapping_mul(0x100_0000_01b3).wrapping_add(u64::from(b))
    }));
    let mut cycles = Cycles::open();
    let counted = cycles.is_some();
    // `count` measurements in blocks, each handed to `record(class, nanoseconds, cycles)`
    let mut measure = |count: usize, rng: &mut StdRng, record: &mut dyn FnMut(usize, f64, f64)| {
        let mut done = 0;
        while done < count {
            let k = BLOCK.min(count - done);
            // input 0 is the untimed opening call of the block
            let classes: Vec<usize> = (0..=k).map(|_| rng.gen_range(0..2)).collect();
            let mut inputs: Vec<I> = classes.iter().map(|&class| prepare(class, rng)).collect();
            for _ in 0..batch {
                op(black_box(&mut inputs[0]));
            }
            for (class, input) in classes.iter().zip(inputs.iter_mut()).skip(1) {
                // the counter is read outside the timed window: the time is measured as
                // without it
                let c0 = cycles.as_mut().map_or(0.0, |c| c.read());
                let start = Instant::now();
                for _ in 0..batch {
                    op(black_box(&mut *input));
                }
                let ns = start.elapsed().as_nanos() as f64;
                let c1 = cycles.as_mut().map_or(0.0, |c| c.read());
                record(*class, ns, c1 - c0);
            }
            let _ = black_box(inputs);
            done += k;
        }
    };
    // warm-up: the percentiles at which the cropped tests cut
    let (mut warm, mut warm_cycles) = (Vec::new(), Vec::new());
    measure((n / 10).max(100), &mut rng, &mut |_, t, c| {
        warm.push(t);
        warm_cycles.push(c);
    });
    let (mut tests, mut tests_cycles) = (Tests::new(warm), Tests::new(warm_cycles));
    measure(n, &mut rng, &mut |class, t, c| {
        tests.push(class, t);
        tests_cycles.push(class, c);
    });
    tests.report(name, batch, fmt_ns);
    if counted {
        tests_cycles.report(&format!("{name} [cycles]"), batch, |c| {
            format!("{c:.0} cyc")
        });
    }
}

// ---------------------------------------------------------------------------------------------
// The targets
// ---------------------------------------------------------------------------------------------

/// The fixed scalar of class 0: full length, a single set bit (a double-and-add would skip
/// almost every addition).
fn sparse_scalar() -> Fr {
    Fr::from(2u64).pow_vartime(&[254, 0, 0, 0])
}

fn curve() {
    println!("-- the curve: bls12_381_plus primitives that the crate calls with secrets");
    let g1 = G1::GENERATOR;
    let g2 = G2Projective::GENERATOR;
    let fixed = sparse_scalar();
    let pick = |class: usize, rng: &mut StdRng| if class == 0 { fixed } else { Fr::uniform(rng) };

    screen("G1 scalar multiplication", 10_000, 2, pick, |k| {
        let _ = black_box(g1 * *k);
    });
    screen("G2 scalar multiplication", 3_000, 1, pick, |k| {
        let _ = black_box(g2 * *k);
    });
    // the crate's own multiplication by a secret scalar (`PrimeGroup::mul_ct`, the regular Straus
    // method of one term): the sparse scalar against random ones, whose recodings both have odd
    // nonzero digits only
    screen(
        "G1 regular Straus multiplication (mul_ct)",
        10_000,
        2,
        pick,
        |k| {
            let _ = black_box(g1.mul_ct(k));
        },
    );
    screen(
        "G2 regular Straus multiplication (mul_ct)",
        3_000,
        1,
        pick,
        |k| {
            let _ = black_box(g2.mul_ct(k));
        },
    );
    // the multi-scalar multiplication of the crate (`sum_of_products` of `bls12_381_plus`), on
    // public points: fixed sparse scalars, one nonzero signed digit each, which a variable-time
    // Straus method would almost entirely skip, against random ones
    let mut rng = StdRng::seed_from_u64(12);
    let points1: Vec<G1> = (0..4).map(|_| G1::uniform(&mut rng)).collect();
    let points2: Vec<G2Projective> = (0..2).map(|_| G2Projective::uniform(&mut rng)).collect();
    let picks = |n: usize| {
        move |class: usize, rng: &mut StdRng| -> Vec<Fr> {
            (0..n)
                .map(|_| if class == 0 { fixed } else { Fr::uniform(rng) })
                .collect()
        }
    };
    screen(
        "G1 multi-scalar multiplication, 2 terms",
        10_000,
        1,
        picks(2),
        |k| {
            let _ = black_box(G1::multi_scalar_mul(&points1[..2], k));
        },
    );
    screen(
        "G1 multi-scalar multiplication, 4 terms",
        10_000,
        1,
        picks(4),
        |k| {
            let _ = black_box(G1::multi_scalar_mul(&points1, k));
        },
    );
    screen(
        "G2 multi-scalar multiplication, 2 terms",
        3_000,
        1,
        picks(2),
        |k| {
            let _ = black_box(G2Projective::multi_scalar_mul(&points2, k));
        },
    );
    // Two fixed classes, to tell a dependence on the values from the processor's history effect
    // (both classes repeat their values): the sparse scalars, whose digits are almost all zero
    // and select the identity, against fixed dense ones (a fixed uniform scalar per term, with
    // nonzero digits), and the dense ones against random scalars.
    let dense: Vec<Fr> = (0..4).map(|_| Fr::uniform(&mut rng)).collect();
    let sparse_or_dense = |n: usize| {
        let dense = dense.clone();
        move |class: usize, _: &mut StdRng| -> Vec<Fr> {
            if class == 0 {
                vec![fixed; n]
            } else {
                dense[..n].to_vec()
            }
        }
    };
    let dense_or_random = |n: usize| {
        let dense = dense.clone();
        move |class: usize, rng: &mut StdRng| -> Vec<Fr> {
            if class == 0 {
                dense[..n].to_vec()
            } else {
                (0..n).map(|_| Fr::uniform(rng)).collect()
            }
        }
    };
    screen(
        "G1 multi-scalar multiplication, 4 terms, sparse vs dense",
        10_000,
        1,
        sparse_or_dense(4),
        |k| {
            let _ = black_box(G1::multi_scalar_mul(&points1, k));
        },
    );
    screen(
        "G1 multi-scalar multiplication, 4 terms, dense vs random",
        10_000,
        1,
        dense_or_random(4),
        |k| {
            let _ = black_box(G1::multi_scalar_mul(&points1, k));
        },
    );
    screen(
        "G2 multi-scalar multiplication, 2 terms, sparse vs dense",
        3_000,
        1,
        sparse_or_dense(2),
        |k| {
            let _ = black_box(G2Projective::multi_scalar_mul(&points2, k));
        },
    );
    screen(
        "G2 multi-scalar multiplication, 2 terms, dense vs random",
        3_000,
        1,
        dense_or_random(2),
        |k| {
            let _ = black_box(G2Projective::multi_scalar_mul(&points2, k));
        },
    );
    let fixed_x = Fr::from(0x1234_5678_9abc_def0u64).square();
    screen(
        "Fr inversion",
        20_000,
        32,
        |class, rng| {
            if class == 0 {
                fixed_x
            } else {
                Fr::uniform(rng)
            }
        },
        |x| {
            let _ = black_box(x.invert());
        },
    );
    let start = Fr::from(3u64);
    screen(
        "Fr multiplication (x256)",
        20_000,
        1,
        |class, rng| {
            if class == 0 {
                Fr::ZERO
            } else {
                Fr::uniform(rng)
            }
        },
        |x| {
            let mut a = start;
            for _ in 0..256 {
                a *= *x;
            }
            let _ = black_box(a);
        },
    );
    let fixed_point = G1Affine::from(g1 * fixed_x);
    let q = G2Affine::from(g2);
    screen(
        "pairing with a secret G1 input",
        2_000,
        1,
        |class, rng| {
            if class == 0 {
                fixed_point
            } else {
                G1Affine::from(g1 * Fr::uniform(rng))
            }
        },
        |p| {
            let _ = black_box(Bls12_381::pairing(&G1::from(*p), &G2Projective::from(q)));
        },
    );
    // the same point in both classes, with the random class's preparation (a scalar
    // multiplication) kept: a control that must pass, as it did not when each input was
    // prepared right before its call
    screen(
        "pairing, the same point in both classes (control)",
        2_000,
        1,
        |class, rng| {
            if class == 1 {
                let _ = black_box(G1Affine::from(g1 * Fr::uniform(rng)));
            }
            fixed_point
        },
        |p| {
            let _ = black_box(Bls12_381::pairing(&G1::from(*p), &G2Projective::from(q)));
        },
    );
}

fn tags() {
    println!("-- protocol: tag evaluation with a secret key");
    let x = Fr::from(0x5ca1_ab1eu64);
    fn run<T: ProtocolTag<G1>>(name: &str, x: Fr) {
        let tag = T::setup(b"dudect/tags").expect("tag parameters");
        let mut rng = StdRng::seed_from_u64(2);
        let fixed = tag.keygen(&mut rng);
        screen(
            name,
            5_000,
            1,
            |class, rng| if class == 0 { fixed } else { tag.keygen(rng) },
            |key| {
                let _ = black_box(tag.eval(key, &x));
            },
        );
    }
    run::<DDH<G1, G1Hasher>>("Tag_DDH eval (usk)", x);
    run::<DY<G1, G1Hasher>>("Tag_DY eval (usk)", x);
}

/// `BlindIssue` with the helper's key fixed (class 0) or one of 256 other keys (class 1), on
/// one public request, the issuance randomness fresh in both classes.
fn blind_issue<B: Base<Bls12_381>>(name: &str) {
    let mut rng = StdRng::seed_from_u64(3);
    let pp = B::setup(b"dudect/blind-issue").expect("parameters");
    let (vk, sk) = B::keygen(&pp, &mut rng);
    let pool: Vec<_> = (0..256).map(|_| B::keygen(&pp, &mut rng).1).collect();
    let usk = Fr::uniform(&mut rng);
    let tau = Fr::uniform(&mut rng);
    let request = B::prepare_issue(&pp, &vk, &usk, &tau).expect("request");
    let mut issuance = StdRng::seed_from_u64(4);
    screen(
        name,
        5_000,
        1,
        |class, rng| {
            if class == 0 {
                256
            } else {
                rng.gen_range(0..256)
            }
        },
        |which| {
            let key = if *which == 256 { &sk } else { &pool[*which] };
            let _ = black_box(B::blind_issue(&pp, key, &request, &mut issuance));
        },
    );
}

/// `PrepareIssue` with `(usk, τ)` fixed (class 0) or random (class 1).
fn prepare_issue<B: Base<Bls12_381>>(name: &str) {
    let mut rng = StdRng::seed_from_u64(13);
    let pp = B::setup(b"dudect/prepare-issue").expect("parameters");
    let (vk, _) = B::keygen(&pp, &mut rng);
    let fixed = (Fr::uniform(&mut rng), Fr::uniform(&mut rng));
    screen(
        name,
        5_000,
        1,
        |class, rng| {
            if class == 0 {
                fixed
            } else {
                (Fr::uniform(rng), Fr::uniform(rng))
            }
        },
        |(usk, tau)| {
            let _ = black_box(B::prepare_issue(&pp, &vk, usk, tau));
        },
    );
}

/// `ReRand` of a credential with its randomness from a fixed (class 0) or random (class 1) seed.
fn rerand<B: Base<Bls12_381>>(name: &str) {
    let mut rng = StdRng::seed_from_u64(14);
    let pp = B::setup(b"dudect/rerand").expect("parameters");
    let (vk, sk) = B::keygen(&pp, &mut rng);
    let (usk, tau) = (Fr::uniform(&mut rng), Fr::uniform(&mut rng));
    let request = B::prepare_issue(&pp, &vk, &usk, &tau).expect("request");
    let pre = B::blind_issue(&pp, &sk, &request, &mut rng).expect("pre-credential");
    let cred = B::unblind(&pp, &vk, &usk, &pre, &tau).expect("credential");
    screen(
        name,
        5_000,
        1,
        |class, rng| StdRng::seed_from_u64(if class == 0 { 9 } else { rng.r#gen() }),
        |seeded| {
            let _ = black_box(B::rerand(&pp, &vk, &usk, &cred, seeded));
        },
    );
}

/// The attester's whole proof (`Protocol::attest`: the show and `π_att`), with its randomness
/// from a fixed (class 0) or random (class 1) seed.
fn attest<B, T>(name: &str)
where
    B: Base<Bls12_381>,
    T: ProtocolTag<G1> + 'static,
{
    type Bk<B, T> = PairingBackend<Bls12_381, B, T>;
    let mut rng = StdRng::seed_from_u64(5);
    let pcreds = Protocol::<Bk<B, T>>::setup(b"dudect/attest").expect("setup");
    let mut helper = pcreds.helper_keygen(Policy::threshold(1).expect("k ≥ 1"), &mut rng);
    let hvk = helper.key().clone();
    let member = pcreds.register(&hvk, &mut rng).expect("register");
    let (message, state) = pcreds
        .request_credential(&hvk, &member, Vec::new(), b"root", &mut rng)
        .expect("request");
    let evaluated = pcreds
        .evaluate_request(&helper, &message, b"root")
        .expect("evaluate");
    let Reply::PreCredential(pre) = pcreds
        .respond(&mut helper, evaluated, Decision::Root, &mut rng)
        .expect("respond")
    else {
        panic!("a root admission issues");
    };
    let cred = pcreds.unblind(&hvk, &member, &pre, state).expect("unblind");
    let newcomer = pcreds.register(&hvk, &mut rng).expect("register");
    let request = pcreds
        .request_attestation(&hvk, &newcomer, b"s", b"c", &mut rng)
        .expect("π_id");
    screen(
        name,
        1_500,
        1,
        |class, rng| {
            let seed = if class == 0 { 7 } else { rng.r#gen() };
            let pending = pcreds
                .receive_attestation_request(&hvk, &request, b"s", b"c")
                .expect("receive");
            (Some(pending), StdRng::seed_from_u64(seed))
        },
        |(pending, rng)| {
            let pending = pending.take().expect("one call per input");
            let _ = black_box(
                pcreds
                    .attest(&hvk, &member, &cred, pending, rng)
                    .expect("attest"),
            );
        },
    );
}

fn protocol() {
    tags();
    println!("-- protocol: the helper's BlindIssue with a secret key (server side)");
    blind_issue::<PS>("Sigma-PS BlindIssue (sk)");
    blind_issue::<BBS<G1Hasher>>("Sigma-BBS BlindIssue (sk: 1/(x+e))");
    // The test above cannot see the dependence on `x`: `e` is fresh and uniform in both classes,
    // so `x + e` is uniform in both. An attacker knows `e` from each reply, so a dependence on
    // `x + e` is one on `x`. Its core, with `y = x + e` fixed or random:
    let mut rng = StdRng::seed_from_u64(8);
    let pp = <BBS<G1Hasher> as Base<Bls12_381>>::setup(b"dudect/blind-issue").expect("pp");
    let (vk, _) = <BBS<G1Hasher> as Base<Bls12_381>>::keygen(&pp, &mut rng);
    let (usk, tau) = (Fr::uniform(&mut rng), Fr::uniform(&mut rng));
    let request = <BBS<G1Hasher> as Base<Bls12_381>>::prepare_issue(&pp, &vk, &usk, &tau)
        .expect("request")
        .0;
    let fixed_y = Fr::uniform(&mut rng);
    screen(
        "Sigma-BBS BlindIssue core (x+e fixed vs random)",
        5_000,
        1,
        |class, rng| {
            if class == 0 {
                fixed_y
            } else {
                Fr::uniform(rng)
            }
        },
        |y| {
            let inverse = y.invert().expect("nonzero");
            let _ = black_box(request * inverse);
        },
    );

    println!("-- protocol: the user's secret randomness");
    prepare_issue::<PS>("Sigma-PS PrepareIssue (usk, tau)");
    prepare_issue::<BBS<G1Hasher>>("Sigma-BBS PrepareIssue (usk, tau)");
    let mut rng = StdRng::seed_from_u64(6);
    type Ps = PS;
    let (vk, sk) = <Ps as Base<Bls12_381>>::keygen(&(), &mut rng);
    let usk = Fr::uniform(&mut rng);
    let tau = Fr::uniform(&mut rng);
    let request = <Ps as Base<Bls12_381>>::prepare_issue(&(), &vk, &usk, &tau).expect("request");
    let pre =
        <Ps as Base<Bls12_381>>::blind_issue(&(), &sk, &request, &mut rng).expect("pre-credential");
    let cred = <Ps as Base<Bls12_381>>::unblind(&(), &vk, &usk, &pre, &tau).expect("credential");
    screen(
        "Sigma-PS ReRand (r, t)",
        5_000,
        1,
        |class, rng| StdRng::seed_from_u64(if class == 0 { 9 } else { rng.r#gen() }),
        |seeded| {
            let _ = black_box(<Ps as Base<Bls12_381>>::rerand(
                &(),
                &vk,
                &usk,
                &cred,
                seeded,
            ));
        },
    );
    rerand::<BBS<G1Hasher>>("Sigma-BBS ReRand (r1, r2)");
    attest::<PS, DDH<G1, G1Hasher>>("Sigma-PS + Tag_DDH attest (masks, r, t)");
    attest::<BBS<G1Hasher>, DDH<G1, G1Hasher>>("Sigma-BBS + Tag_DDH attest (masks, r1, r2)");
}

#[cfg(feature = "lattice")]
fn lattice() {
    use predicate_credential_system::{
        kiprf::lwr::LWR,
        lattice::{D, Q, Rq, Ternary, oracles},
        pcreds::lattice::base::{VSIS, VSISSigningKey, VSISTape},
        serialization::WireFormat,
    };
    println!("-- lattice: the trapdoor (SampPre), the LWR key, PrepareIssue and Verify");
    let mut rng = StdRng::seed_from_u64(10);
    let pp = VSIS::setup(b"dudect/vsis");
    let (vk, sk) = VSIS::keygen(&mut rng);
    let pool: Vec<_> = (0..16).map(|_| VSIS::keygen(&mut rng).1).collect();
    // 16 copies of the fixed key, decoded separately: the control below rotates through 16
    // allocations in BOTH classes, so that the keys differ only in value, not in how often each
    // one is used (an expanded key is large, and the cache keeps the more frequent ones).
    let bytes = WireFormat::to_bytes(&sk).expect("encoding");
    let copies: Vec<VSISSigningKey> = (0..16)
        .map(|_| WireFormat::from_bytes(&bytes).expect("decoding"))
        .collect();
    let usk = Ternary::sample(&mut rng);
    let tape = VSISTape::sample(&mut rng);
    let request = VSIS::prepare_issue(&pp, &usk, &tape).expect("C");
    let mut issuance = StdRng::seed_from_u64(11);
    screen(
        "Sigma-vSIS BlindIssue (trapdoor)",
        3_000,
        1,
        |class, rng| if class == 0 { 16 } else { rng.gen_range(0..16) },
        |which| {
            let key = if *which == 16 { &sk } else { &pool[*which] };
            let _ = black_box(VSIS::blind_issue(&pp, key, &request, &mut issuance).expect("σ̂"));
        },
    );
    screen(
        "Sigma-vSIS BlindIssue (trapdoor, 16 copies)",
        3_000,
        1,
        |class, rng| (class, rng.gen_range(0..16)),
        |(class, which)| {
            let key = if *class == 0 {
                &copies[*which]
            } else {
                &pool[*which]
            };
            let _ = black_box(VSIS::blind_issue(&pp, key, &request, &mut issuance).expect("σ̂"));
        },
    );
    // the same with 16 copies in class 1 too: two identical keys, a test that must pass
    let other: Vec<VSISSigningKey> = (0..16)
        .map(|_| WireFormat::from_bytes(&bytes).expect("decoding"))
        .collect();
    screen(
        "Sigma-vSIS BlindIssue (same key in both)",
        3_000,
        1,
        |class, rng| (class, rng.gen_range(0..16)),
        |(class, which)| {
            let key = if *class == 0 {
                &copies[*which]
            } else {
                &other[*which]
            };
            let _ = black_box(VSIS::blind_issue(&pp, key, &request, &mut issuance).expect("σ̂"));
        },
    );
    // SampPre with the key fixed and its target fixed or random.
    let target = |rng: &mut StdRng| {
        let c: Vec<i64> = (0..D).map(|_| rng.gen_range(0..i64::from(Q))).collect();
        Rq::from_i64(&c).expect("t")
    };
    let t0 = target(&mut rng);
    let mut coins = StdRng::seed_from_u64(12);
    screen(
        "Sigma-vSIS SampPre (target)",
        3_000,
        1,
        |class, rng| if class == 0 { t0.clone() } else { target(rng) },
        |t| {
            let _ = black_box(sk.sample_preimage(t, &mut coins).expect("s"));
        },
    );
    let (fixed_usk, fixed_tape) = (Ternary::sample(&mut rng), VSISTape::sample(&mut rng));
    screen(
        "Sigma-vSIS PrepareIssue (usk, x0)",
        10_000,
        4,
        |class, rng| {
            if class == 0 {
                (fixed_usk.clone(), VSISTape::new(fixed_tape.x0().clone()))
            } else {
                (Ternary::sample(rng), VSISTape::sample(rng))
            }
        },
        |(usk, tape)| {
            let _ = black_box(VSIS::prepare_issue(&pp, usk, tape));
        },
    );
    // The holder's check: 16 copies of one credential against 16 credentials.
    let credential = |rng: &mut StdRng| {
        let (usk, tape) = (Ternary::sample(rng), VSISTape::sample(rng));
        let c = VSIS::prepare_issue(&pp, &usk, &tape).expect("C");
        let pre = VSIS::blind_issue(&pp, &sk, &c, rng).expect("σ̂");
        let cred = VSIS::unblind(&pp, &vk, &usk, &pre, &tape).expect("σ");
        (usk, cred)
    };
    let one = credential(&mut rng);
    let same: Vec<_> = (0..16).map(|_| (one.0.clone(), one.1.clone())).collect();
    let many: Vec<_> = (0..16).map(|_| credential(&mut rng)).collect();
    screen(
        "Sigma-vSIS Verify (preimage, usk)",
        3_000,
        4,
        |class, rng| (class, rng.gen_range(0..16)),
        |(class, which)| {
            let (usk, cred) = if *class == 0 {
                &same[*which]
            } else {
                &many[*which]
            };
            assert!(black_box(VSIS::verify(&pp, &vk, usk, cred)));
        },
    );
    let x0 = oracles::identifier_point(b"dudect/lwr", &[7u8; 32]);
    let fixed = LWR.keygen(&mut rng);
    screen(
        "Tag_LWR eval (usk)",
        10_000,
        4,
        |class, rng| {
            if class == 0 {
                fixed.clone()
            } else {
                LWR.keygen(rng)
            }
        },
        |key| {
            let _ = black_box(LWR.eval_with_error(key, &x0));
        },
    );
}

/// The UOV instantiation (feature `uov`): the helper's `BlindIssue` with its signing key (an
/// expanded key is about 278 KB, so the controls of `Σ-vSIS` apply: 16 copies, and the same key
/// in both classes), the tag and the commitment with the user's key, the holder's check of a
/// credential, and an attestation with the attester's whole witness.
#[cfg(feature = "uov")]
fn uov() {
    use predicate_credential_system::{
        kiprf::hash::{HashTagKey, TagHash},
        pcreds::uov::{
            Fast, UovBackend,
            base::{SigmaUov, UovCredential, UovSigningKey, UovTape},
        },
        serialization::WireFormat,
    };
    println!("-- uov: the signing key, the tag key, the credential and the provers' witnesses");
    let mut rng = StdRng::seed_from_u64(12);
    let (vk, sk) = SigmaUov::keygen(&mut rng);
    let pool: Vec<UovSigningKey> = (0..16).map(|_| SigmaUov::keygen(&mut rng).1).collect();
    let bytes = WireFormat::to_bytes(&sk).expect("encoding");
    let decode = || -> Vec<UovSigningKey> {
        (0..16)
            .map(|_| WireFormat::from_bytes(&bytes).expect("decoding"))
            .collect()
    };
    let (copies, other) = (decode(), decode());
    let usk = HashTagKey::from_bytes(rng.r#gen());
    let tape = UovTape::sample(&mut rng);
    let request = SigmaUov::prepare_issue(&usk, &tape);
    let mut issuance = StdRng::seed_from_u64(13);
    screen(
        "Sigma-UOV BlindIssue (signing key)",
        5_000,
        1,
        |class, rng| if class == 0 { 16 } else { rng.gen_range(0..16) },
        |which| {
            let key = if *which == 16 { &sk } else { &pool[*which] };
            let _ = black_box(SigmaUov::blind_issue(key, &request, &mut issuance).expect("σ̂"));
        },
    );
    screen(
        "Sigma-UOV BlindIssue (signing key, 16 copies)",
        5_000,
        1,
        |class, rng| (class, rng.gen_range(0..16)),
        |(class, which)| {
            let key = if *class == 0 {
                &copies[*which]
            } else {
                &pool[*which]
            };
            let _ = black_box(SigmaUov::blind_issue(key, &request, &mut issuance).expect("σ̂"));
        },
    );
    // two identical keys, 16 copies each: a test that must pass
    screen(
        "Sigma-UOV BlindIssue (same key in both)",
        5_000,
        1,
        |class, rng| (class, rng.gen_range(0..16)),
        |(class, which)| {
            let key = if *class == 0 {
                &copies[*which]
            } else {
                &other[*which]
            };
            let _ = black_box(SigmaUov::blind_issue(key, &request, &mut issuance).expect("σ̂"));
        },
    );
    let point = [0x5au8; 32];
    let fixed: [u8; 16] = rng.r#gen();
    screen(
        "Tag_Hash eval (usk)",
        20_000,
        16,
        |class, rng| HashTagKey::from_bytes(if class == 0 { fixed } else { rng.r#gen() }),
        |key| {
            let _ = black_box(TagHash.eval(key, &point));
        },
    );
    let fixed_tape: [u8; 16] = rng.r#gen();
    screen(
        "Sigma-UOV PrepareIssue (usk, rho)",
        20_000,
        16,
        |class, rng| {
            if class == 0 {
                (
                    HashTagKey::from_bytes(fixed),
                    UovTape::from_bytes(fixed_tape),
                )
            } else {
                (HashTagKey::from_bytes(rng.r#gen()), UovTape::sample(rng))
            }
        },
        |(usk, tape)| {
            let _ = black_box(SigmaUov::prepare_issue(usk, tape));
        },
    );
    // the holder's check of its credential: one fixed credential (index 64) or one of 64 others
    let credentials: Vec<(HashTagKey, UovCredential)> = (0..65)
        .map(|_| {
            let usk = HashTagKey::from_bytes(rng.r#gen());
            let tape = UovTape::sample(&mut rng);
            let request = SigmaUov::prepare_issue(&usk, &tape);
            let pre = SigmaUov::blind_issue(&sk, &request, &mut rng).expect("σ̂");
            let cred = SigmaUov::unblind(&vk, &usk, &pre, &tape).expect("σ");
            (usk, cred)
        })
        .collect();
    screen(
        "Sigma-UOV Verify (credential)",
        10_000,
        1,
        |class, rng| if class == 0 { 64 } else { rng.gen_range(0..64) },
        |which| {
            let (usk, cred) = &credentials[*which];
            let _ = black_box(SigmaUov::verify(&vk, usk, cred));
        },
    );
    // the fixed credential in 64 copies, which the fixed class rotates through, so that both
    // classes read their inputs from 64 places: a dependence on where the input lies (one hot
    // credential against 64), not on its value, passes here
    let copies: Vec<(HashTagKey, UovCredential)> =
        (0..64).map(|_| credentials[64].clone()).collect();
    screen(
        "Sigma-UOV Verify (credential, 64 copies)",
        10_000,
        1,
        |class, rng| (class, rng.gen_range(0..64)),
        |(class, which)| {
            let (usk, cred) = if *class == 0 {
                &copies[*which]
            } else {
                &credentials[*which]
            };
            let _ = black_box(SigmaUov::verify(&vk, usk, cred));
        },
    );
    // the same credential in both classes, 64 copies each: a test that must pass
    let others: Vec<(HashTagKey, UovCredential)> =
        (0..64).map(|_| credentials[64].clone()).collect();
    screen(
        "Sigma-UOV Verify (same credential in both)",
        10_000,
        1,
        |class, rng| (class, rng.gen_range(0..64)),
        |(class, which)| {
            let (usk, cred) = if *class == 0 {
                &copies[*which]
            } else {
                &others[*which]
            };
            let _ = black_box(SigmaUov::verify(&vk, usk, cred));
        },
    );
    // by value: each call checks its own copy of its credential, made in the block's buffer of
    // inputs for both classes, so that the two classes read from the same places with the same
    // history and differ only in the values. The copy comes from one of 64 places for both
    // classes (the 64 copies of the fixed credential, or the 64 others), drawn the same way, so
    // that preparing an input costs the same in both classes too: a call's own class counts in
    // its block, and a block of costlier preparations could slow its calls. The cycles see where
    // an input lies (the two controls above flag in cycles, with the same values in both
    // classes), and this design takes that away.
    screen(
        "Sigma-UOV Verify (credential by value)",
        10_000,
        1,
        |class, rng| {
            let which = rng.gen_range(0..64);
            if class == 0 {
                copies[which].clone()
            } else {
                credentials[which].clone()
            }
        },
        |(usk, cred)| {
            let _ = black_box(SigmaUov::verify(&vk, usk, cred));
        },
    );
    // the same credential in both classes, by value, prepared the same way: a test that must pass
    screen(
        "Sigma-UOV Verify (same credential by value)",
        10_000,
        1,
        |class, rng| {
            let which = rng.gen_range(0..64);
            if class == 0 {
                copies[which].clone()
            } else {
                others[which].clone()
            }
        },
        |(usk, cred)| {
            let _ = black_box(SigmaUov::verify(&vk, usk, cred));
        },
    );
    // an attestation: one fixed member (index 8) or one of 8 others, fresh coins in both
    let pcreds = Protocol::<UovBackend<Fast>>::setup(b"dudect/uov").expect("setup");
    let mut helper = pcreds.helper_keygen(Policy::threshold(1).expect("k ≥ 1"), &mut rng);
    let hvk = helper.key().clone();
    let members: Vec<_> = (0..9)
        .map(|i| {
            let member = pcreds.register(&hvk, &mut rng).expect("register");
            let ssid = format!("root-{i}").into_bytes();
            let (message, state) = pcreds
                .request_credential(&hvk, &member, Vec::new(), &ssid, &mut rng)
                .expect("request");
            let evaluated = pcreds
                .evaluate_request(&helper, &message, &ssid)
                .expect("evaluate");
            let Reply::PreCredential(pre) = pcreds
                .respond(&mut helper, evaluated, Decision::Root, &mut rng)
                .expect("respond")
            else {
                panic!("a root admission issues");
            };
            let cred = pcreds.unblind(&hvk, &member, &pre, state).expect("unblind");
            (member, cred)
        })
        .collect();
    let newcomer = pcreds.register(&hvk, &mut rng).expect("register");
    let attestation_request = pcreds
        .request_attestation(&hvk, &newcomer, b"s", b"c", &mut rng)
        .expect("π_id");
    screen(
        "UOV attestation (witness: usk, credential)",
        1_500,
        1,
        |class, rng| {
            let which = if class == 0 { 8 } else { rng.gen_range(0..8) };
            let pending = pcreds
                .receive_attestation_request(&hvk, &attestation_request, b"s", b"c")
                .expect("receive");
            (which, Some(pending), StdRng::seed_from_u64(rng.r#gen()))
        },
        |(which, pending, rng)| {
            let (member, cred) = &members[*which];
            let pending = pending.take().expect("one call per input");
            let _ = black_box(
                pcreds
                    .attest(&hvk, member, cred, pending, rng)
                    .expect("attest"),
            );
        },
    );
    // the other three provers: one fixed member (index 8) or one of 8 others, fresh coins in both
    let member = |class: usize, rng: &mut StdRng| {
        let which = if class == 0 { 8 } else { rng.gen_range(0..8) };
        (which, StdRng::seed_from_u64(rng.r#gen()))
    };
    screen(
        "UOV attestation request (witness: usk)",
        1_500,
        1,
        member,
        |(which, rng)| {
            let (user, _) = &members[*which];
            let _ = black_box(
                pcreds
                    .request_attestation(&hvk, user, b"s", b"c", rng)
                    .expect("π_id"),
            );
        },
    );
    screen(
        "UOV credential request (witness: usk, fresh rho)",
        1_500,
        1,
        member,
        |(which, rng)| {
            let (user, _) = &members[*which];
            let _ = black_box(
                pcreds
                    .request_credential(&hvk, user, Vec::new(), b"r", rng)
                    .expect("π_iss"),
            );
        },
    );
    screen(
        "UOV membership proof (witness: usk, credential)",
        1_500,
        1,
        member,
        |(which, rng)| {
            let (user, cred) = &members[*which];
            let _ = black_box(pcreds.prove(&hvk, user, cred, b"m", rng).expect("π_prove"));
        },
    );
}

/// One primitive of GF(2⁸) in four tests, `make(Some(v))` setting its secret to `v` (a scalar,
/// or every byte of a vector) and `make(None)` drawing it uniformly: 0 against uniform, the
/// classic test, then 0x53 against uniform, and 0 against 0x53 and 0xff, both fixed. A processor
/// that times an operand by whether it changed since the last call fails the first two tests
/// and passes the last two, while one that times its value fails the last two as well.
#[cfg(feature = "uov")]
fn field_screen<I>(
    name: &str,
    measurements: usize,
    batch: usize,
    make: impl Fn(Option<u8>, &mut StdRng) -> I,
    mut op: impl FnMut(&mut I),
) {
    for (test, fixed, other) in [
        ("0 against uniform", 0u8, None),
        ("0x53 against uniform", 0x53, None),
        ("0 against 0x53", 0, Some(0x53u8)),
        ("0 against 0xff", 0, Some(0xff)),
    ] {
        screen(
            &format!("{name} ({test})"),
            measurements,
            batch,
            |class, rng| make(if class == 0 { Some(fixed) } else { other }, rng),
            &mut op,
        );
    }
}

/// The arithmetic of GF(2⁸) under the UOV signature (feature `uov`), primitive by primitive
/// ([`field_screen`]): the scalar product, the inverse of a pivot, the vector products of the
/// portable path (that of targets with neither NEON nor SSSE3, and of products shorter than 16
/// bytes), the scaling of a row, which every target runs, and the vector product of this target
/// (NEON on AArch64, on x86-64 the widest it has from SSSE3 on).
#[cfg(feature = "uov")]
fn uov_field() {
    use uov::field::{MulTable, inv, madd, mul, portable, scale};
    println!("-- GF(2^8) of uov: a secret fixed or uniform, four tests per primitive");
    let bytes = |rng: &mut StdRng, n: usize| -> Vec<u8> { (0..n).map(|_| rng.r#gen()).collect() };
    let scalar = |v: Option<u8>, rng: &mut StdRng| -> u8 { v.unwrap_or_else(|| rng.r#gen()) };
    let vector = |v: Option<u8>, rng: &mut StdRng, n: usize| -> Vec<u8> {
        v.map_or_else(|| bytes(rng, n), |v| vec![v; n])
    };
    field_screen(
        "GF(2^8) mul, operand",
        20_000,
        256,
        |v, rng| (scalar(v, rng), rng.r#gen::<u8>()),
        |(a, b)| {
            let _ = black_box(mul(black_box(*a), *b));
        },
    );
    field_screen("GF(2^8) inv, pivot", 20_000, 64, scalar, |a| {
        let _ = black_box(inv(black_box(*a)));
    });
    // a row of the linear system (m + 1 = 46 bytes) and the linear part of signing (m² = 2025)
    for (n, batch) in [(46usize, 32usize), (2025, 1)] {
        field_screen(
            &format!("GF(2^8) madd, portable, {n} bytes, scalar"),
            20_000,
            batch,
            |v, rng| (bytes(rng, n), bytes(rng, n), scalar(v, rng)),
            |(acc, x, c)| portable::madd_table(acc, x, &MulTable::new(*c)),
        );
    }
    field_screen(
        "GF(2^8) madd, portable, 46 bytes, vector",
        20_000,
        32,
        |v, rng| (bytes(rng, 46), vector(v, rng, 46), rng.r#gen::<u8>()),
        |(acc, x, c)| portable::madd_table(acc, x, &MulTable::new(*c)),
    );
    // the vinegar part of the public map: 74 entries of 45 bytes, scaled by the vinegar vector
    field_screen(
        "GF(2^8) dot_entries, portable, vinegar",
        10_000,
        1,
        |v, rng| {
            let tables: Vec<MulTable> = (0..74).map(|_| MulTable::new(scalar(v, rng))).collect();
            (vec![0u8; 45], bytes(rng, 74 * 45), tables)
        },
        |(acc, entries, tables)| portable::dot_entries(acc, entries, tables),
    );
    // repeated on its own output, the scaling by 0 works on a zero row after the first call
    field_screen(
        "GF(2^8) scale, 46 bytes, scalar",
        20_000,
        32,
        |v, rng| (bytes(rng, 46), scalar(v, rng)),
        |(x, c)| scale(x, *c),
    );
    // so that only the scalar is fixed, a copy of the same random row before every call
    field_screen(
        "GF(2^8) scale, 46 bytes, scalar, fresh row",
        20_000,
        32,
        |v, rng| (bytes(rng, 46), vec![0u8; 46], scalar(v, rng)),
        |(row, x, c)| {
            x.copy_from_slice(row);
            scale(x, *c);
        },
    );
    field_screen(
        "GF(2^8) madd, this target, 2025 bytes, scalar",
        20_000,
        4,
        |v, rng| (bytes(rng, 2025), bytes(rng, 2025), scalar(v, rng)),
        |(acc, x, c)| madd(acc, x, *c),
    );
    field_screen(
        "GF(2^8) madd, this target, 46 bytes, vector",
        20_000,
        64,
        |v, rng| (bytes(rng, 46), vector(v, rng, 46), rng.r#gen::<u8>()),
        |(acc, x, c)| madd(acc, x, *c),
    );
}

fn main() {
    // `DUDECT_DIT=1`: every target with Arm's DIT set (the operations that set it themselves
    // nest their guards in this one), to see what DIT changes in the field arithmetic
    #[cfg(feature = "uov")]
    let _dit = (std::env::var("DUDECT_DIT").as_deref() == Ok("1"))
        .then(side_channel_toolkit::dit::DitGuard::new);
    println!(
        "dudect screening (fixed vs random secret, Welch t, |t| > 4.5 = leak), scale {}{}",
        scale(),
        dit_note()
    );
    curve();
    protocol();
    #[cfg(feature = "lattice")]
    lattice();
    #[cfg(feature = "uov")]
    uov();
    #[cfg(feature = "uov")]
    uov_field();
}
