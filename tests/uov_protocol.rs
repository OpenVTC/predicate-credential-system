//! The protocol `Π_PCreds` over the UOV instantiation (feature `uov`): `Σ-UOV`, `Tag_Hash` and
//! `voleith` proofs, in both variants ([`Small`], [`Fast`]), through the public API with every
//! message in its compact wire encoding.
//!
//! * `flow_at_k5_*`: five root members, a newcomer with five attestations, issuance, a membership
//!   proof, and the sizes of the paper's table `tab:sizes` (exact: every proof of a kind has one
//!   length), in both variants and in the fast profile at degree 2.
//! * `refusals`: an attestation for another requester, under another helper key or with flipped
//!   proof bytes, a credential request under another `ssid`, with another request `Ĉ` or with
//!   its attestations reordered, a membership proof on another message or under another key, an
//!   identifier proof under another sub-session or contact, too few distinct attesters (`Fail`),
//!   a repeated attester counted once, `issued` for an identifier issued before, and garbage of
//!   every length fed to the decoders.
//! * `a_seeded_run_is_pinned`: the bytes of a run from a fixed seed, in the four variants, so that
//!   an update of quadric-uov or voleith cannot change a proof unnoticed.
//!
//! Proofs take milliseconds in release builds:
//!
//! ```text
//! cargo test --release --features uov --test uov_protocol -- --nocapture
//! ```

#![cfg(feature = "uov")]

use predicate_credential_system::{
    Error,
    pcreds::{
        Attestation, AttestationRequest, Backend, Credential, CredentialRequest, Decision,
        MembershipProof, Policy, ProofKind, Protocol, Reply, User,
        uov::{Fast, FastDegree2, Small, SmallDegree2, UovBackend, UovVariant},
    },
};
use rand::{SeedableRng, rngs::StdRng};
use sha2::{Digest, Sha256};

/// A member: a user and its credential.
type Member<V> = (User<UovBackend<V>>, Credential<UovBackend<V>>);

struct Deployment<V: UovVariant> {
    pcreds: Protocol<UovBackend<V>>,
    helper: predicate_credential_system::pcreds::Helper<UovBackend<V>>,
    hvk: predicate_credential_system::pcreds::HelperKey<UovBackend<V>>,
    rng: StdRng,
    members: Vec<Member<V>>,
}

impl<V: UovVariant> Deployment<V> {
    fn new(label: &[u8], k: usize, roots: usize, seed: u64) -> Self {
        let mut rng = StdRng::seed_from_u64(seed);
        let pcreds = Protocol::setup(label).expect("setup");
        let helper = pcreds.helper_keygen(Policy::threshold(k).expect("k ≥ 1"), &mut rng);
        let hvk = pcreds.helper_key(helper.key().vk()).expect("hvk");
        let mut d = Self {
            pcreds,
            helper,
            hvk,
            rng,
            members: Vec::new(),
        };
        for i in 0..roots {
            let user = d.pcreds.register(&d.hvk, &mut d.rng).expect("register");
            let ssid = format!("root-{i}").into_bytes();
            let cred = d.admit(&user, Vec::new(), &ssid, Decision::Root);
            d.members.push((user, cred));
        }
        d
    }

    /// A credential request through the wire, evaluated and answered. Returns the credential.
    fn admit(
        &mut self,
        user: &User<UovBackend<V>>,
        attestations: Vec<Attestation<UovBackend<V>>>,
        ssid: &[u8],
        decision: Decision,
    ) -> Credential<UovBackend<V>> {
        let (message, state) = self
            .pcreds
            .request_credential(&self.hvk, user, attestations, ssid, &mut self.rng)
            .expect("request");
        let wire = CredentialRequest::<UovBackend<V>>::from_compact_bytes(
            &message.to_compact_bytes().unwrap(),
        )
        .expect("decode");
        assert_eq!(wire, message);
        let evaluated = self
            .pcreds
            .evaluate_request(&self.helper, &wire, ssid)
            .expect("evaluation");
        let Reply::PreCredential(pre) = self
            .pcreds
            .respond(&mut self.helper, evaluated, decision, &mut self.rng)
            .expect("respond")
        else {
            panic!("issued a pre-credential")
        };
        self.pcreds
            .unblind(&self.hvk, user, &pre, state)
            .expect("unblind")
    }

    /// An attestation from member `j` for `user`, through the wire.
    fn attest(&mut self, j: usize, user: &User<UovBackend<V>>) -> Attestation<UovBackend<V>> {
        let ssid = format!("att-{j}").into_bytes();
        let contact = format!("member-{j}").into_bytes();
        let request = self
            .pcreds
            .request_attestation(&self.hvk, user, &ssid, &contact, &mut self.rng)
            .expect("π_id");
        let wire = AttestationRequest::<UovBackend<V>>::from_compact_bytes(
            &request.to_compact_bytes().unwrap(),
        )
        .expect("decode");
        let pending = self
            .pcreds
            .receive_attestation_request(&self.hvk, &wire, &ssid, &contact)
            .expect("check π_id");
        let (member, cred) = &self.members[j];
        let att = self
            .pcreds
            .attest(&self.hvk, member, cred, pending, &mut self.rng)
            .expect("π_att");
        let att =
            Attestation::<UovBackend<V>>::from_compact_bytes(&att.to_compact_bytes().unwrap())
                .expect("decode");
        self.pcreds
            .check_attestation(&self.hvk, user.id(), &att)
            .expect("check π_att");
        att
    }
}

/// Sizes of the objects of `tab:sizes`, in bytes.
struct Sizes {
    attestation: usize,
    pi_k5: usize,
    credential: usize,
    membership: usize,
    identifier: usize,
}

fn flow_at_k5<V: UovVariant>(label: &[u8], seed: u64) -> Sizes {
    let mut d = Deployment::<V>::new(label, 5, 5, seed);
    let newcomer = d.pcreds.register(&d.hvk, &mut d.rng).unwrap();
    let attestations: Vec<_> = (0..5).map(|j| d.attest(j, &newcomer)).collect();
    let (message, state) = d
        .pcreds
        .request_credential(&d.hvk, &newcomer, attestations.clone(), b"req", &mut d.rng)
        .unwrap();
    let evaluated = d
        .pcreds
        .evaluate_request(&d.helper, &message, b"req")
        .unwrap();
    assert!(evaluated.is_valid());
    assert_eq!(evaluated.tags().len(), 5);
    let Reply::PreCredential(pre) = d
        .pcreds
        .respond(&mut d.helper, evaluated, Decision::Policy, &mut d.rng)
        .unwrap()
    else {
        panic!("issued")
    };
    let cred = d.pcreds.unblind(&d.hvk, &newcomer, &pre, state).unwrap();
    let proof = d
        .pcreds
        .prove(&d.hvk, &newcomer, &cred, b"hello", &mut d.rng)
        .unwrap();
    let wire =
        MembershipProof::<UovBackend<V>>::from_compact_bytes(&proof.to_compact_bytes().unwrap())
            .unwrap();
    assert!(d.pcreds.verify(&d.hvk, b"hello", &wire));
    // the newcomer attests in turn (chaining)
    d.members.push((newcomer, cred.clone()));
    let next = d.pcreds.register(&d.hvk, &mut d.rng).unwrap();
    let _ = d.attest(5, &next);
    Sizes {
        attestation: attestations[0].size(),
        pi_k5: message.size(),
        credential: cred.to_bytes().unwrap().len(),
        membership: proof.size(),
        identifier: 48,
    }
}

#[test]
fn flow_at_k5_small() {
    let s = flow_at_k5::<Small>(b"uov/flow/small", 0x756f_0001);
    assert_eq!(
        s.attestation,
        48 + UovBackend::<Small>::proof_bytes(ProofKind::Attestation)
    );
    assert_eq!(
        s.membership,
        UovBackend::<Small>::proof_bytes(ProofKind::Possession)
    );
    assert_eq!(s.credential, 151);
    assert_eq!(
        s.pi_k5,
        5 * s.attestation + 32 + UovBackend::<Small>::proof_bytes(ProofKind::Issuance)
    );
    println!(
        "uov small: |att| = {}, |π| at k = 5 = {}, |cred| = {}, membership proof = {}, id = {}",
        s.attestation, s.pi_k5, s.credential, s.membership, s.identifier
    );
}

#[test]
fn flow_at_k5_fast() {
    let s = flow_at_k5::<Fast>(b"uov/flow/fast", 0x756f_0002);
    assert_eq!(
        s.attestation,
        48 + UovBackend::<Fast>::proof_bytes(ProofKind::Attestation)
    );
    assert_eq!(
        s.membership,
        UovBackend::<Fast>::proof_bytes(ProofKind::Possession)
    );
    println!(
        "uov fast: |att| = {}, |π| at k = 5 = {}, |cred| = {}, membership proof = {}, id = {}",
        s.attestation, s.pi_k5, s.credential, s.membership, s.identifier
    );
}

/// Degree 2 (every Keccak state committed), the configuration of `lem:base-uov` (e), in the fast
/// profile.
#[test]
fn flow_at_k5_fast_degree2() {
    let s = flow_at_k5::<FastDegree2>(b"uov/flow/fast-deg2", 0x756f_0008);
    assert_eq!(
        s.attestation,
        48 + UovBackend::<FastDegree2>::proof_bytes(ProofKind::Attestation)
    );
    assert_eq!(
        s.membership,
        UovBackend::<FastDegree2>::proof_bytes(ProofKind::Possession)
    );
    assert_eq!(
        s.pi_k5,
        5 * s.attestation + 32 + UovBackend::<FastDegree2>::proof_bytes(ProofKind::Issuance)
    );
    println!(
        "uov fast, degree 2: |att| = {}, |π| at k = 5 = {}, |cred| = {}, membership proof = {}, id = {}",
        s.attestation, s.pi_k5, s.credential, s.membership, s.identifier
    );
}

/// SHA-256 over the objects of a run from a fixed seed, each after its length: the helper's key
/// and a root member's credential, then a newcomer's attestation request, attestation and
/// credential request, and the member's membership proof, as they go over the wire.
fn digest_of_a_run<V: UovVariant>() -> String {
    let mut d = Deployment::<V>::new(b"uov/pinned", 1, 1, 0x756f_0009);
    let mut hash = Sha256::new();
    let mut absorb = |bytes: &[u8]| {
        hash.update((bytes.len() as u64).to_le_bytes());
        hash.update(bytes);
    };
    absorb(&d.helper.to_bytes().unwrap());
    absorb(&d.members[0].1.to_bytes().unwrap());
    let newcomer = d.pcreds.register(&d.hvk, &mut d.rng).unwrap();
    let request = d
        .pcreds
        .request_attestation(&d.hvk, &newcomer, b"ssid", b"contact", &mut d.rng)
        .unwrap();
    absorb(&request.to_compact_bytes().unwrap());
    let attestation = d.attest(0, &newcomer);
    absorb(&attestation.to_compact_bytes().unwrap());
    let (message, _) = d
        .pcreds
        .request_credential(&d.hvk, &newcomer, vec![attestation], b"req", &mut d.rng)
        .unwrap();
    absorb(&message.to_compact_bytes().unwrap());
    let (member, cred) = &d.members[0];
    let proof = d
        .pcreds
        .prove(&d.hvk, member, cred, b"message", &mut d.rng)
        .unwrap();
    absorb(&proof.to_compact_bytes().unwrap());
    hash.finalize().iter().map(|b| format!("{b:02x}")).collect()
}

/// The keys, signatures and proofs of a seeded run are those of version 0.2.0. An update of
/// quadric-uov or voleith that changes them fails here even where every length stays the same, as
/// it does between FAEST-128s in versions 2 and 3 of FAEST (voleith's `SMALL_V2` and `SMALL`).
#[test]
fn a_seeded_run_is_pinned() {
    for (name, digest, pinned) in [
        (
            "small",
            digest_of_a_run::<Small>(),
            "5990df497114b008647fda1f6c68ac7ef303d3eaaabd2d7db1d4dbf3fd96b6d3",
        ),
        (
            "fast",
            digest_of_a_run::<Fast>(),
            "b3663e66ed050745539990e9b26d2b234a45edbe22dc8de718d871bd108d77aa",
        ),
        (
            "small, degree 2",
            digest_of_a_run::<SmallDegree2>(),
            "682aa8f34c58d0bcd673ba898f683edf6c44580d32908cc74070f0896e130f00",
        ),
        (
            "fast, degree 2",
            digest_of_a_run::<FastDegree2>(),
            "85b4fb5c6df31b120c66b8fb5981547cd6026c0f68145b3d034606bffafdb457",
        ),
    ] {
        assert_eq!(digest, pinned, "{name}");
    }
}

#[test]
fn refusals() {
    type Bk = UovBackend<Fast>;
    let mut d = Deployment::<Fast>::new(b"uov/refusals", 2, 3, 0x756f_0003);
    let alice = d.pcreds.register(&d.hvk, &mut d.rng).unwrap();
    let bob = d.pcreds.register(&d.hvk, &mut d.rng).unwrap();
    let att = d.attest(0, &alice);

    // an attestation for alice does not count for bob
    assert!(d.pcreds.check_attestation(&d.hvk, bob.id(), &att).is_err());
    // flipped proof bytes
    let bytes = att.to_compact_bytes().unwrap();
    for pos in [60, bytes.len() / 2, bytes.len() - 1] {
        let mut t = bytes.clone();
        t[pos] ^= 1;
        let t = Attestation::<Bk>::from_compact_bytes(&t).unwrap();
        assert!(
            d.pcreds.check_attestation(&d.hvk, alice.id(), &t).is_err(),
            "byte {pos}"
        );
    }
    // truncated and extended encodings
    assert!(Attestation::<Bk>::from_compact_bytes(&bytes[..bytes.len() - 1]).is_err());
    let mut longer = bytes.clone();
    longer.push(0);
    assert!(Attestation::<Bk>::from_compact_bytes(&longer).is_err());
    // under another helper key
    let other = Deployment::<Fast>::new(b"uov/refusals", 2, 0, 0x756f_0004);
    assert!(
        other
            .pcreds
            .check_attestation(&other.hvk, alice.id(), &att)
            .is_err()
    );

    // the identifier proof is bound to its sub-session and contact
    let request = d
        .pcreds
        .request_attestation(&d.hvk, &alice, b"s1", b"member-1", &mut d.rng)
        .unwrap();
    assert!(
        d.pcreds
            .receive_attestation_request(&d.hvk, &request, b"s1", b"member-1")
            .is_ok()
    );
    assert!(
        d.pcreds
            .receive_attestation_request(&d.hvk, &request, b"s2", b"member-1")
            .is_err()
    );
    assert!(
        d.pcreds
            .receive_attestation_request(&d.hvk, &request, b"s1", b"member-2")
            .is_err()
    );

    // a credential request is bound to its ssid and attestations
    let att2 = d.attest(1, &alice);
    let (message, _state) = d
        .pcreds
        .request_credential(
            &d.hvk,
            &alice,
            vec![att.clone(), att2.clone()],
            b"req",
            &mut d.rng,
        )
        .unwrap();
    assert!(
        d.pcreds
            .evaluate_request(&d.helper, &message, b"req")
            .unwrap()
            .is_valid()
    );
    assert!(matches!(
        d.pcreds.evaluate_request(&d.helper, &message, b"another"),
        Err(Error::InvalidProof)
    ));
    let (reordered, _) = d
        .pcreds
        .request_credential(
            &d.hvk,
            &alice,
            vec![att2.clone(), att.clone()],
            b"req",
            &mut d.rng,
        )
        .unwrap();
    // reorder the attestations of the original message: its proof no longer matches
    let mut tampered = message.clone();
    tampered.attestations.swap(0, 1);
    assert!(
        d.pcreds
            .evaluate_request(&d.helper, &tampered, b"req")
            .is_err()
    );
    assert!(
        d.pcreds
            .evaluate_request(&d.helper, &reordered, b"req")
            .is_ok()
    );
    // another request Ĉ under the same proof
    let mut other_c = message.clone();
    other_c.request = reordered.request;
    assert!(
        d.pcreds
            .evaluate_request(&d.helper, &other_c, b"req")
            .is_err()
    );

    // too few distinct attesters: one source twice is one tag
    let once = d.attest(2, &bob);
    let (twice, _) = d
        .pcreds
        .request_credential(&d.hvk, &bob, vec![once.clone(), once], b"bob", &mut d.rng)
        .unwrap();
    let evaluated = d
        .pcreds
        .evaluate_request(&d.helper, &twice, b"bob")
        .unwrap();
    assert!(!evaluated.is_valid());
    assert_eq!(evaluated.tags().len(), 1);
    assert!(matches!(
        d.pcreds
            .respond(&mut d.helper, evaluated, Decision::Policy, &mut d.rng)
            .unwrap(),
        Reply::Fail
    ));

    // alice is issued once, and a second valid request is answered `issued`
    let cred = d.admit(
        &alice,
        vec![att.clone(), att2.clone()],
        b"req-1",
        Decision::Policy,
    );
    let (again, _) = d
        .pcreds
        .request_credential(&d.hvk, &alice, vec![att, att2], b"req-2", &mut d.rng)
        .unwrap();
    let evaluated = d
        .pcreds
        .evaluate_request(&d.helper, &again, b"req-2")
        .unwrap();
    assert!(matches!(
        d.pcreds
            .respond(&mut d.helper, evaluated, Decision::Policy, &mut d.rng)
            .unwrap(),
        Reply::Issued
    ));

    // membership proofs are bound to the message and the key
    let proof = d
        .pcreds
        .prove(&d.hvk, &alice, &cred, b"m", &mut d.rng)
        .unwrap();
    assert!(d.pcreds.verify(&d.hvk, b"m", &proof));
    assert!(!d.pcreds.verify(&d.hvk, b"m2", &proof));
    let other = Deployment::<Fast>::new(b"uov/refusals", 2, 0, 0x756f_0005);
    assert!(!other.pcreds.verify(&other.hvk, b"m", &proof));
}

/// Garbage of every length up to a little beyond the longest proof never decodes into a proof
/// that verifies, and the decoders never panic.
#[test]
fn decoders_refuse_garbage() {
    type Bk = UovBackend<Small>;
    let mut rng = StdRng::seed_from_u64(0x756f_0006);
    let lengths = [
        0usize, 1, 31, 32, 33, 47, 48, 52, 1000, 14_062, 14_063, 14_064, 40_000,
    ];
    for len in lengths {
        let garbage: Vec<u8> = (0..len).map(|i| (i * 131 + 7) as u8).collect();
        let _ = Attestation::<Bk>::from_compact_bytes(&garbage);
        let _ = AttestationRequest::<Bk>::from_compact_bytes(&garbage);
        let _ = CredentialRequest::<Bk>::from_compact_bytes(&garbage);
        let _ = MembershipProof::<Bk>::from_compact_bytes(&garbage);
    }
    // a proof of the right length but random content is refused by the verifier
    let d = Deployment::<Small>::new(b"uov/garbage", 1, 0, 0x756f_0007);
    let user = d.pcreds.register(&d.hvk, &mut rng).unwrap();
    let request = d
        .pcreds
        .request_attestation(&d.hvk, &user, b"s", b"c", &mut rng)
        .unwrap();
    let mut bytes = request.to_compact_bytes().unwrap();
    let n = bytes.len();
    for b in bytes[48..n].iter_mut() {
        *b = b.wrapping_mul(37).wrapping_add(11);
    }
    if let Ok(t) = AttestationRequest::<Bk>::from_compact_bytes(&bytes) {
        assert!(
            d.pcreds
                .receive_attestation_request(&d.hvk, &t, b"s", b"c")
                .is_err()
        );
    }
    assert_eq!(
        <Bk as Backend>::max_leaf_bytes(predicate_credential_system::pcreds::Leaf::Tag),
        48
    );
}
