//! The constant-time check of the UOV instantiation under Valgrind's Memcheck, on the binary as
//! built (side-channel-toolkit's hooks, the method of ctgrind and TIMECOP). Every random byte is secret
//! ([`SecretRng`]), and so is the state that each party keeps, while the messages between the
//! parties are made public as they are sent ([`publish`]). Memcheck then reports each branch and
//! each memory address that depends on a secret, but for the decisions that the code reveals on
//! purpose, which it marks public itself (a singular system, the verdict of a check, a
//! Fiat–Shamir challenge, a public key, the refusal of an invalid input). On x86-64 or AArch64
//! Linux:
//!
//! ```text
//! cargo test --release --features uov,constant-time,ctgrind --test ct_valgrind --no-run
//! valgrind --error-exitcode=1 --track-origins=yes --suppressions=tests/ct_valgrind.supp <the binary that cargo names>
//! ```
//!
//! The variant `curve` checks the pairing-based multiplications by secrets, the crate's regular
//! Straus method (`PrimeGroup::mul_ct` and `PrimeGroup::multi_scalar_mul`) in `G_1` and `G_2`
//! with secret scalars and a secret point, and the variant `pairing` a pairing of a secret `G_1`
//! and a secret `G_2` point, as the holder's check of its credential computes one. The pairing
//! meets two branches of `bls12_381_plus` on values derived from secrets that cannot go the other
//! way, the unwrap of an inverse whose input is never zero (in `batch_normalize` and in the final
//! exponentiation), which `tests/ct_valgrind.supp` suppresses and nothing else.
//!
//! The protocol runs once per variant: `fast`, `small`, `fast-deg2` and `small-deg2`. All six
//! variants run unless `CT_VALGRIND_VARIANTS` names some of them (comma-separated). Each run also refuses a
//! tampered pre-credential, a tampered credential, and a proof with the credential of another
//! user. The newcomer keeps the pre-credential it receives secret ([`keep_secret`]), since the
//! credential holds it, so that its proofs are checked with it secret. Without the feature
//! `ctgrind`, or outside Valgrind, it runs the same operations and checks nothing.
//!
//! With the feature `lattice`, the variant `lattice` (named in `CT_VALGRIND_VARIANTS`) runs the
//! same protocol with the lattice backend. With the features `ctgrind` of Jali 0.5.0 and
//! ntru-trapdoor 0.2.2, which the feature `ctgrind` selects and which mark public what their
//! protocols reveal by design, and the marks of this crate (the requests, the tags, the verdicts
//! of the checks), it reports nothing, key generation with ntru-trapdoor's constant-time
//! NTRUSolve included, and CI runs it (`docs/constant-time.md`).

use predicate_credential_system::{
    kiprf::{KIPRF, hash::TagHash},
    pcreds::{
        Backend, Decision, IssuanceState, Policy, Protocol, Reply,
        uov::{Fast, FastDegree2, Small, SmallDegree2, UovBackend},
    },
    serialization::WireFormat,
};
use rand::{CryptoRng, RngCore, SeedableRng, rngs::StdRng};
use side_channel_toolkit::ctgrind::{public, running_on_valgrind, secret};

/// A random number generator whose every output is secret.
struct SecretRng(StdRng);

impl RngCore for SecretRng {
    fn next_u32(&mut self) -> u32 {
        let mut x = self.0.next_u32();
        secret(&mut x);
        x
    }

    fn next_u64(&mut self) -> u64 {
        let mut x = self.0.next_u64();
        secret(&mut x);
        x
    }

    fn fill_bytes(&mut self, dest: &mut [u8]) {
        self.0.fill_bytes(dest);
        secret(dest);
    }

    fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), rand::Error> {
        self.fill_bytes(dest);
        Ok(())
    }
}

impl CryptoRng for SecretRng {}

/// `x` as its receiver gets it: encoded, made public, decoded.
fn publish<T: WireFormat>(x: &T) -> T {
    let mut bytes = x.to_bytes().expect("encoding");
    public(&mut bytes[..]);
    T::from_bytes(&bytes).expect("decoding")
}

/// `x` as its receiver keeps it: encoded, its bytes marked secret, decoded. The holder of a
/// credential keeps it secret once received, so that the use of it in a proof is checked.
fn keep_secret<T: WireFormat>(x: &T) -> T {
    let mut bytes = x.to_bytes().expect("encoding");
    secret(&mut bytes[..]);
    T::from_bytes(&bytes).expect("decoding")
}

/// Runs `f`, its name printed first, so that Memcheck's reports can be placed.
fn step<T>(name: &str, f: impl FnOnce() -> T) -> T {
    eprintln!("ct_valgrind: {name}");
    f()
}

fn main() {
    eprintln!(
        "ct_valgrind: {}",
        if running_on_valgrind() {
            "under Valgrind, every secret marked undefined"
        } else {
            "not under Valgrind, or built without the feature `ctgrind`: nothing is checked"
        }
    );
    // the code that runs, which the check covers: Valgrind hides the instructions that it does
    // not know (AVX-512, GFNI, VAES), so that the crates choose others under it
    let backends = voleith::backends();
    eprintln!(
        "ct_valgrind: GF(2^8) by {}, GF(2^128) by {}, Keccak by {}, AES by {}",
        uov::Backend::selected(),
        backends.products,
        backends.keccak,
        backends.aes,
    );
    let mut rng = SecretRng(StdRng::seed_from_u64(0x6374_7667));

    // the signature scheme alone: key generation from a secret seed, signing with the secret
    // key, and the public map at a secret point (as the holder of a credential evaluates it)
    let params = uov::Params::IP;
    let mut seed = [0u8; uov::SK_SEED_BYTES];
    rng.fill_bytes(&mut seed);
    let pair = step("uov: key generation", || {
        uov::keygen_from_seed(&params, &seed)
    });
    let mut salt = [0u8; uov::SALT_BYTES];
    rng.fill_bytes(&mut salt);
    let signature = step("uov: signing", || {
        pair.secret
            .sign_with_salt(b"message", &salt)
            .expect("signature")
    });
    let mut pk_bytes = pair.public.to_bytes();
    public(&mut pk_bytes[..]);
    let pk = uov::CompressedPublicKey::from_bytes(&params, &pk_bytes)
        .expect("public key")
        .expand();
    let image = step("uov: the public map at a secret point", || {
        pk.eval(signature.s())
    });
    assert_eq!(image.len(), params.m());
    let key = step("uov: the expansion of a secret seed", || {
        uov::SecretKey::from_seed(&params, &seed)
    });
    drop(key);

    // the tag with a secret key at a public point
    let usk = TagHash.keygen(&mut rng);
    let point = [0x5au8; 32];
    let tag = step("Tag_Hash: evaluation", || TagHash.eval(&usk, &point));
    assert!(tag.is_some());

    let names = std::env::var("CT_VALGRIND_VARIANTS")
        .unwrap_or_else(|_| "curve,pairing,fast,small,fast-deg2,small-deg2".into());
    for name in names.split(',').map(str::trim).filter(|n| !n.is_empty()) {
        match name {
            "curve" => curve(&mut rng),
            "pairing" => pairing(&mut rng),
            "fast" => protocol::<UovBackend<Fast>>(name, &mut rng),
            "small" => protocol::<UovBackend<Small>>(name, &mut rng),
            "fast-deg2" => protocol::<UovBackend<FastDegree2>>(name, &mut rng),
            "small-deg2" => protocol::<UovBackend<SmallDegree2>>(name, &mut rng),
            #[cfg(feature = "lattice")]
            "lattice" => protocol::<predicate_credential_system::pcreds::lattice::LatticeBackend>(
                name, &mut rng,
            ),
            other => panic!(
                "unknown variant {other:?}: curve, pairing, fast, small, fast-deg2, small-deg2 or lattice"
            ),
        }
    }
    eprintln!("ct_valgrind: done");
}

/// A scalar of 64 secret bytes, reduced in constant time.
fn secret_scalar(rng: &mut SecretRng) -> predicate_credential_system::curve::Scalar {
    let mut wide = [0u8; 64];
    rng.fill_bytes(&mut wide);
    predicate_credential_system::curve::Scalar::from_bytes_wide(&wide)
}

/// `s` made public: its canonical bytes marked public, decoded.
fn declassify_scalar(
    s: &predicate_credential_system::curve::Scalar,
) -> predicate_credential_system::curve::Scalar {
    use ff::PrimeField as _;
    let mut repr = s.to_repr();
    public(repr.as_mut());
    Option::from(predicate_credential_system::curve::Scalar::from_repr(repr)).expect("scalar")
}

/// `x` made public: its encoding marked public, decoded.
fn declassify<G: predicate_credential_system::curve::PrimeGroup>(x: &G) -> G {
    let mut bytes = Vec::new();
    x.write_encoded(&mut bytes);
    public(&mut bytes[..]);
    G::read_encoded(&bytes).expect("decoding")
}

/// The pairing-based multiplications by secrets (variant `curve`): the crate's regular Straus
/// method, `PrimeGroup::mul_ct` and `PrimeGroup::multi_scalar_mul`, in `G_1` and `G_2`, with
/// secret scalars and a secret point. The results are made public and compared with the
/// library's `*` on public copies of the scalars.
fn curve(rng: &mut SecretRng) {
    use predicate_credential_system::curve::{G1Projective, G2Projective, PrimeGroup, Scalar};

    eprintln!("ct_valgrind: the pairing-based multiplications by secrets");
    let k: Vec<Scalar> = (0..4).map(|_| secret_scalar(rng)).collect();
    let g1 = G1Projective::GENERATOR;
    let g2 = G2Projective::GENERATOR;
    let points: Vec<G1Projective> = (8..12u64).map(|i| g1 * Scalar::from(i)).collect();

    let a = step("curve: G_1 mul_ct, a secret scalar", || g1.mul_ct(&k[0]));
    let b = step("curve: G_1 mul_ct, a secret point and scalar", || {
        a.mul_ct(&k[1])
    });
    let c = step("curve: G_1 multi_scalar_mul, 4 secret scalars", || {
        G1Projective::multi_scalar_mul(&points, &k)
    });
    let d = step("curve: G_2 mul_ct, a secret scalar", || g2.mul_ct(&k[2]));
    let e = step(
        "curve: G_2 multi_scalar_mul, a secret point among 2 terms",
        || G2Projective::multi_scalar_mul(&[g2, d], &k[..2]),
    );

    let k: Vec<Scalar> = k.iter().map(declassify_scalar).collect();
    assert!(declassify(&a) == g1 * k[0]);
    assert!(declassify(&b) == g1 * (k[0] * k[1]));
    let sum: G1Projective = points.iter().zip(&k).map(|(p, s)| *p * s).sum();
    assert!(declassify(&c) == sum);
    assert!(declassify(&d) == g2 * k[2]);
    assert!(declassify(&e) == g2 * (k[0] + k[2] * k[1]));
}

/// A pairing of a secret `G_1` and a secret `G_2` point (variant `pairing`), as the holder's
/// check of its credential computes one.
fn pairing(rng: &mut SecretRng) {
    use predicate_credential_system::curve::{
        Bls12_381, G1Projective, G2Projective, Pairing, PrimeGroup,
    };

    eprintln!("ct_valgrind: a pairing of secret points");
    let k1 = secret_scalar(rng);
    let k2 = secret_scalar(rng);
    let p = G1Projective::GENERATOR.mul_ct(&k1);
    let q = G2Projective::GENERATOR.mul_ct(&k2);
    let gt = step("pairing: a secret G_1 and a secret G_2 point", || {
        Bls12_381::multi_pairing(&[(p, q)])
    });
    let (k1, k2) = (declassify_scalar(&k1), declassify_scalar(&k2));
    let expected =
        Bls12_381::multi_pairing(&[(G1Projective::GENERATOR, G2Projective::GENERATOR)]) * (k1 * k2);
    assert!(declassify(&gt) == expected);
}

/// The protocol with the UOV backend: two users, an attestation, a credential with it, a
/// membership proof, and the refusals of invalid inputs that involve secrets.
fn protocol<B: Backend>(name: &str, rng: &mut SecretRng) {
    eprintln!("ct_valgrind: the protocol with {name}");
    let pcreds = Protocol::<B>::setup(b"ct-valgrind").expect("setup");
    let mut helper = step("helper: key generation", || {
        pcreds.helper_keygen(Policy::threshold(1).expect("k ≥ 1"), rng)
    });
    let vk = publish(helper.key().vk());
    let hvk = pcreds.helper_key(&vk).expect("hvk");

    let root = step("user: register", || {
        pcreds.register(&hvk, rng).expect("register")
    });
    let (message, state) = step("user: request_credential (root, π_iss)", || {
        pcreds
            .request_credential(&hvk, &root, Vec::new(), b"root", rng)
            .expect("request")
    });
    let message = publish(&message);
    let evaluated = pcreds
        .evaluate_request(&helper, &message, b"root")
        .expect("evaluation");
    let reply = step("helper: respond (BlindIssue)", || {
        pcreds
            .respond(&mut helper, evaluated, Decision::Root, rng)
            .expect("reply")
    });
    let Reply::PreCredential(pre) = publish(&reply) else {
        panic!("a root admission issues");
    };
    // a copy of the state, through its encoding (as the requester stores it), for the refusal
    let copy =
        IssuanceState::<B>::from_bytes(&state.to_bytes().expect("encoding")).expect("decoding");
    let mut bytes = pre.to_bytes().expect("encoding");
    bytes[0] ^= 1;
    let tampered = <B as Backend>::PreCredential::from_bytes(&bytes).expect("decoding");
    step("user: unblind a tampered pre-credential (refused)", || {
        assert!(pcreds.unblind(&hvk, &root, &tampered, copy).is_err());
    });
    let root_cred = step("user: unblind (Verify)", || {
        pcreds.unblind(&hvk, &root, &pre, state).expect("unblind")
    });

    let newcomer = step("user: register", || {
        pcreds.register(&hvk, rng).expect("register")
    });
    let att_request = step("newcomer: request_attestation (π_id)", || {
        pcreds
            .request_attestation(&hvk, &newcomer, b"att", b"contact", rng)
            .expect("π_id")
    });
    let att_request = publish(&att_request);
    let pending = pcreds
        .receive_attestation_request(&hvk, &att_request, b"att", b"contact")
        .expect("π_id checks");
    let attestation = step("attester: attest (π_att)", || {
        pcreds
            .attest(&hvk, &root, &root_cred, pending, rng)
            .expect("attestation")
    });
    let attestation = publish(&attestation);
    let (message, state) = step("newcomer: request_credential (k = 1, π_iss)", || {
        pcreds
            .request_credential(&hvk, &newcomer, vec![attestation], b"req", rng)
            .expect("request")
    });
    let message = publish(&message);
    let evaluated = pcreds
        .evaluate_request(&helper, &message, b"req")
        .expect("evaluation");
    let reply = step("helper: respond (BlindIssue)", || {
        pcreds
            .respond(&mut helper, evaluated, Decision::Policy, rng)
            .expect("reply")
    });
    let Reply::PreCredential(pre) = publish(&reply) else {
        panic!("the policy admits");
    };
    let pre = step(
        "newcomer: keep the pre-credential secret (decoding)",
        || keep_secret(&pre),
    );
    let cred = step("newcomer: unblind (Verify)", || {
        pcreds
            .unblind(&hvk, &newcomer, &pre, state)
            .expect("unblind")
    });

    // a credential read back from storage, with one bit of `s` flipped
    let mut bytes = WireFormat::to_bytes(cred.as_inner()).expect("encoding");
    bytes[0] ^= 1;
    let tampered = <B as Backend>::Credential::from_bytes(&bytes).expect("decoding");
    step(
        "newcomer: credential() of a tampered credential (refused)",
        || {
            assert!(pcreds.credential(&hvk, &newcomer, tampered).is_err());
        },
    );
    step(
        "root: verify_credential of the newcomer's credential (refused)",
        || {
            assert!(!pcreds.verify_credential(&hvk, &root, &cred));
        },
    );
    step(
        "root: prove with the newcomer's credential (refused)",
        || {
            assert!(pcreds.prove(&hvk, &root, &cred, b"message", rng).is_err());
        },
    );

    let proof = step("newcomer: prove (π_prove)", || {
        pcreds
            .prove(&hvk, &newcomer, &cred, b"message", rng)
            .expect("π_prove")
    });
    let proof = publish(&proof);
    assert!(pcreds.verify(&hvk, b"message", &proof));
}
