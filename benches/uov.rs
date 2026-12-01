//! Criterion benchmarks of the UOV instantiation (feature `uov`): the credential base `Σ-UOV`
//! and the protocol `Π_PCreds` at the UOV backend in both variants, at the threshold `k = 5` of
//! the paper's tables. The groups `small` and `fast` prove SHAKE256 with constraints of degree
//! 16, and `small-deg2` and `fast-deg2` with constraints of degree 2.
//!
//! ```text
//! cargo bench --bench uov --features uov
//! cargo bench --bench uov --features uov -- uov-pcreds/small      # one group (a regex)
//! cargo bench --bench uov --features uov -- --test                # sizes, every benchmark once
//! ```
//!
//! Each protocol group first prints the OBJECT SIZES at `k = 5` (the columns of `tab:sizes`:
//! `|att|`, `|π|` at `k = 5`, `|cred|`, the membership proof), then measures. The functions are
//! the columns of `tab:comparison`, each party's algorithm on its own (inputs prepared outside
//! the timed closure):
//!
//! | group | id | the paper's column | includes |
//! |---|---|---|---|
//! | `uov-sigma` | `keygen` | | `KeyGen` (UOV key generation, the expansion of `hvk`) |
//! | | `prepare_issue`, `blind_issue` | Helper, issue (`blind_issue`) | `H_com`, and one UOV signature |
//! | | `verify`, `unblind` | | `H_com`, `Hash`, `P(s)` |
//! | | `hvk_decode`, `sk_decode` | | the expansion of a received `hvk`, and of a stored `sk` |
//! | `uov-pcreds/<variant>` | `attest` | Attester, attest | `x_Q`, the tag, `π_att` |
//! | | `check_attestation` | Recipient, check | the check of one attestation |
//! | | `request_credential/k=5` | Requester, request | `PrepareIssue` and `π_iss` |
//! | | `unblind` | Requester, unblind | `Unblind` with `Verify` |
//! | | `evaluate_request/k=5` | Helper, check (`k = 5`) | `π_iss`, five attestations, the count |
//! | | `prove`, `verify` | Membership | `π_prove` and its check |
//! | | `request_attestation`, `receive_attestation_request` | | `π_id` and its check |
//!
//! Single-threaded (the proof system has no parallelism). Numbers depend on the machine and the
//! compiler: record them with `rustc --version` and the commit.

use std::{hint::black_box, time::Duration};

use criterion::{BenchmarkId, Criterion};
use predicate_credential_system::{
    kiprf::hash::HashTagKey,
    pcreds::{
        Decision, IssuanceState, Policy, Protocol, Reply,
        uov::{
            Fast, FastDegree2, Small, SmallDegree2, UovBackend, UovVariant,
            base::{SigmaUov, UovSigningKey, UovTape, UovVerificationKey},
        },
    },
    serialization::WireFormat,
};
use rand::{Rng, SeedableRng, rngs::StdRng};

/// The threshold of the paper's tables.
const K: usize = 5;

fn bench_sigma(c: &mut Criterion) {
    let mut rng = StdRng::seed_from_u64(0x7375_0001);
    let (vk, sk) = SigmaUov::keygen(&mut rng);
    let usk = HashTagKey::from_bytes(rng.r#gen());
    let tape = UovTape::sample(&mut rng);
    let request = SigmaUov::prepare_issue(&usk, &tape);
    let pre = SigmaUov::blind_issue(&sk, &request, &mut rng).expect("σ̂");
    let cred = SigmaUov::unblind(&vk, &usk, &pre, &tape).expect("σ");
    let vk_bytes = WireFormat::to_bytes(&vk).expect("hvk");
    let sk_bytes = WireFormat::to_bytes(&sk).expect("sk");

    let mut group = c.benchmark_group("uov-sigma");
    group.bench_function("keygen", |b| b.iter(|| SigmaUov::keygen(&mut rng)));
    group.bench_function("prepare_issue", |b| {
        b.iter(|| SigmaUov::prepare_issue(black_box(&usk), &tape))
    });
    group.bench_function("blind_issue", |b| {
        b.iter(|| SigmaUov::blind_issue(&sk, black_box(&request), &mut rng))
    });
    group.bench_function("verify", |b| {
        b.iter(|| assert!(SigmaUov::verify(&vk, &usk, black_box(&cred))))
    });
    group.bench_function("unblind", |b| {
        b.iter(|| SigmaUov::unblind(&vk, &usk, black_box(&pre), &tape))
    });
    group.bench_function("hvk_decode", |b| {
        b.iter(|| <UovVerificationKey as WireFormat>::from_bytes(black_box(&vk_bytes)))
    });
    group.bench_function("sk_decode", |b| {
        b.iter(|| <UovSigningKey as WireFormat>::from_bytes(black_box(&sk_bytes)))
    });
    group.finish();
}

fn bench_pcreds<V: UovVariant>(c: &mut Criterion, name: &str, seed: u64) {
    type P<V> = Protocol<UovBackend<V>>;
    let mut rng = StdRng::seed_from_u64(seed);
    let pcreds = P::<V>::setup(format!("bench/uov/{name}").as_bytes()).expect("pp");
    let policy = Policy::threshold(K).expect("k ≥ 1");
    let mut helper = pcreds.helper_keygen(policy, &mut rng);
    let hvk = pcreds.helper_key(helper.key().vk()).expect("hvk");

    let roots: Vec<_> = (0..K)
        .map(|i| {
            let user = pcreds.register(&hvk, &mut rng).expect("register");
            let ssid = format!("root-{i}").into_bytes();
            let (message, state) = pcreds
                .request_credential(&hvk, &user, Vec::new(), &ssid, &mut rng)
                .expect("request");
            let evaluated = pcreds
                .evaluate_request(&helper, &message, &ssid)
                .expect("evaluation");
            let Reply::PreCredential(pre) = pcreds
                .respond(&mut helper, evaluated, Decision::Root, &mut rng)
                .expect("root admission")
            else {
                panic!("a root admission issues")
            };
            let cred = pcreds.unblind(&hvk, &user, &pre, state).expect("unblind");
            (user, cred)
        })
        .collect();
    let newcomer = pcreds.register(&hvk, &mut rng).expect("register");
    let (ssid, contact) = (b"att".to_vec(), b"member@example".to_vec());
    let att_request = pcreds
        .request_attestation(&hvk, &newcomer, &ssid, &contact, &mut rng)
        .expect("π_id");
    let pending = || {
        pcreds
            .receive_attestation_request(&hvk, &att_request, &ssid, &contact)
            .expect("check π_id")
    };
    let attestations: Vec<_> = roots
        .iter()
        .map(|(user, cred)| {
            pcreds
                .attest(&hvk, user, cred, pending(), &mut rng)
                .expect("attestation")
        })
        .collect();
    let (message, state) = pcreds
        .request_credential(&hvk, &newcomer, attestations.clone(), b"req", &mut rng)
        .expect("request");
    let evaluated = pcreds
        .evaluate_request(&helper, &message, b"req")
        .expect("evaluation");
    assert!(evaluated.is_valid());
    let Reply::PreCredential(pre) = pcreds
        .respond(&mut helper, evaluated, Decision::Policy, &mut rng)
        .expect("issuance")
    else {
        panic!("issued")
    };
    let stored = state.to_bytes().expect("τ");
    let cred = pcreds
        .unblind(&hvk, &newcomer, &pre, state)
        .expect("unblind");
    let membership = pcreds
        .prove(&hvk, &newcomer, &cred, b"m", &mut rng)
        .expect("π_prove");

    println!(
        "uov-pcreds/{name}: object sizes at k = {K} (variant {})",
        V::NAME
    );
    for (object, bytes) in [
        (
            "helper key hvk",
            WireFormat::to_bytes(hvk.vk()).expect("hvk").len(),
        ),
        (
            "helper (digest, hvk, sk)",
            helper.to_bytes().expect("helper").len(),
        ),
        (
            "user (usk, id, digest, helper)",
            newcomer.to_bytes().expect("user").len(),
        ),
        (
            "identifier id",
            WireFormat::to_bytes(newcomer.id()).expect("id").len(),
        ),
        ("attestation request (id, π_id)", att_request.compact_size()),
        ("attestation (t, π_att)", attestations[0].size()),
        ("|π| (k attestations, Ĉ, π_iss)", message.size()),
        ("credential request on the wire", message.compact_size()),
        ("credential σ", cred.to_bytes().expect("σ").len()),
        ("membership proof (π_prove)", membership.size()),
    ] {
        println!("  {object}: {bytes} bytes");
    }

    let mut group = c.benchmark_group(format!("uov-pcreds/{name}"));
    group.sample_size(20);
    group.measurement_time(Duration::from_secs(4));
    let (root, root_cred) = &roots[0];
    group.bench_function("attest", |b| {
        b.iter_batched(
            pending,
            |pending| pcreds.attest(&hvk, root, root_cred, pending, &mut rng),
            criterion::BatchSize::PerIteration,
        )
    });
    group.bench_function("check_attestation", |b| {
        b.iter(|| pcreds.check_attestation(&hvk, newcomer.id(), black_box(&attestations[0])))
    });
    group.bench_function(
        BenchmarkId::new("request_credential", format!("k={K}")),
        |b| {
            b.iter(|| {
                pcreds.request_credential(&hvk, &newcomer, attestations.clone(), b"req", &mut rng)
            })
        },
    );
    group.bench_function("unblind", |b| {
        b.iter_batched(
            || IssuanceState::from_bytes(&stored).expect("τ"),
            |state| pcreds.unblind(&hvk, &newcomer, black_box(&pre), state),
            criterion::BatchSize::SmallInput,
        )
    });
    group.bench_function(
        BenchmarkId::new("evaluate_request", format!("k={K}")),
        |b| b.iter(|| pcreds.evaluate_request(&helper, black_box(&message), b"req")),
    );
    group.bench_function("prove", |b| {
        b.iter(|| pcreds.prove(&hvk, &newcomer, &cred, b"m", &mut rng))
    });
    group.bench_function("verify", |b| {
        b.iter(|| assert!(pcreds.verify(&hvk, b"m", black_box(&membership))))
    });
    group.bench_function("request_attestation", |b| {
        b.iter(|| pcreds.request_attestation(&hvk, &newcomer, &ssid, &contact, &mut rng))
    });
    group.bench_function("receive_attestation_request", |b| {
        b.iter(|| {
            pcreds.receive_attestation_request(&hvk, black_box(&att_request), &ssid, &contact)
        })
    });
    group.finish();
}

fn main() {
    let mut criterion = Criterion::default().configure_from_args();
    bench_sigma(&mut criterion);
    bench_pcreds::<Small>(&mut criterion, "small", 0x756f_7301);
    bench_pcreds::<Fast>(&mut criterion, "fast", 0x756f_7302);
    bench_pcreds::<SmallDegree2>(&mut criterion, "small-deg2", 0x756f_7303);
    bench_pcreds::<FastDegree2>(&mut criterion, "fast-deg2", 0x756f_7304);
    criterion.final_summary();
}
