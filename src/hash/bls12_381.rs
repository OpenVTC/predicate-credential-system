//! Hash-to-group oracles for BLS12-381 (`H_2 = htag`, §2.1 and §3.1.1).
//!
//! The hash-to-curve oracles of the library name a concrete curve here, as a hash to a curve is
//! specific to the curve. (The other modules that name BLS12-381 are [`crate::curve`] and
//! [`crate::pcreds::pairing::ietf`].)
//!
//! Implementation notes:
//!
//! * [`G1Hasher`] and [`G2Hasher`] wrap the RFC 9380 suites `BLS12381G1_XMD:SHA-256_SSWU_RO_`
//!   and `BLS12381G2_XMD:SHA-256_SSWU_RO_` as implemented by `bls12_381_plus` (`hash` with
//!   `expand_message_xmd` over SHA-256: hash to two field elements, map both to the curve, add,
//!   clear the cofactor). Their outputs are those of arkworks' suites, which earlier versions of
//!   this crate used (the known answers below are unchanged).
//! * The suite is applied to the framed input [`oracle_input`]`(deployment, counter, msg)` under
//!   the tag `PCS-V1 ‖ dst_suffix`, so an output is *not* the RFC hash of the bare `msg`.
//! * Outputs lie in the prime-order subgroup. The identity is a possible output of the RFC map
//!   (with negligible probability); since the range of `htag` is `G_1 \ {1}`, such an output is
//!   re-hashed with the next counter value.
//! * The inputs are public (identifiers, labels, counters), so the running time of the hash may
//!   depend on them.

use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use hash2curve::ExpandMsgXmd;
use sha2_0_11::Sha256;

use super::{HashToGroup, domain_separation_tag, oracle_input};
use crate::{
    curve::{G1Projective, G2Projective, PrimeGroup},
    error::Error,
};

/// `expand_message_xmd` with SHA-256, the expander of both suites.
type Xmd = ExpandMsgXmd<Sha256>;

/// RFC 9380 suite `BLS12381G1_XMD:SHA-256_SSWU_RO_` under the domain-separation tag `dst`.
fn g1_suite(msg: &[u8], dst: &[u8]) -> G1Projective {
    G1Projective::hash::<Xmd>(msg, dst)
}

/// RFC 9380 suite `BLS12381G2_XMD:SHA-256_SSWU_RO_` under the domain-separation tag `dst`.
fn g2_suite(msg: &[u8], dst: &[u8]) -> G2Projective {
    G2Projective::hash::<Xmd>(msg, dst)
}

/// Hashes with increasing counters until the output is not the identity.
///
/// An identity output has probability about `1/p`, so the loop terminates after one iteration in
/// practice. The suites never fail: the tag `PCS-V1 ‖ dst_suffix` is never empty.
fn hash_to_group<G: PrimeGroup>(
    suite: fn(&[u8], &[u8]) -> G,
    domain: &[u8],
    dst_suffix: &[u8],
    msg: &[u8],
) -> G {
    let dst = domain_separation_tag(dst_suffix);
    let mut counter = 0u64;
    loop {
        let point = suite(&oracle_input(domain, counter, msg), &dst);
        if !bool::from(point.is_identity()) {
            return point;
        }
        counter = counter.wrapping_add(1);
    }
}

macro_rules! bls12_381_hasher {
    ($(#[$doc:meta])* $name:ident, $group:ty, $suite:path) => {
        $(#[$doc])*
        #[derive(Clone, Debug, PartialEq, Eq, CanonicalSerialize, CanonicalDeserialize)]
        pub struct $name {
            domain: Vec<u8>,
        }

        impl HashToGroup<$group> for $name {
            fn new(domain: &[u8]) -> Result<Self, Error> {
                Ok(Self {
                    domain: domain.to_vec(),
                })
            }

            fn domain(&self) -> &[u8] {
                &self.domain
            }

            fn hash(&self, dst_suffix: &[u8], msg: &[u8]) -> $group {
                hash_to_group::<$group>($suite, &self.domain, dst_suffix, msg)
            }
        }
    };
}

bls12_381_hasher!(
    /// Random oracle into `G_1 \ {1}` of BLS12-381; instantiates `htag` for `Tag_DDH`.
    G1Hasher,
    G1Projective,
    g1_suite
);
bls12_381_hasher!(
    /// Random oracle into `G_2 \ {1}` of BLS12-381.
    G2Hasher,
    G2Projective,
    g2_suite
);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        curve::{G1Affine, G2Affine, Scalar as Fr},
        hash::{H2_SUFFIX, scalar_bytes},
        serialization::WireFormat,
    };

    fn hex(bytes: &[u8]) -> String {
        bytes.iter().map(|b| format!("{b:02x}")).collect()
    }

    #[test]
    fn outputs_are_valid_non_identity_subgroup_points() {
        let h1 = G1Hasher::new(b"test").unwrap();
        let h2 = G2Hasher::new(b"test").unwrap();
        for i in 0u64..32 {
            let msg = i.to_le_bytes();
            let p = h1.hash(H2_SUFFIX, &msg);
            assert!(!bool::from(p.is_identity()));
            assert!(bool::from(G1Affine::from(p).is_torsion_free()));
            // validated decoding re-checks curve and subgroup membership
            assert_eq!(G1Projective::read_encoded(&p.encoded()), Some(p));

            let q = h2.hash(H2_SUFFIX, &msg);
            assert!(!bool::from(q.is_identity()));
            assert!(bool::from(G2Affine::from(q).is_torsion_free()));
            assert_eq!(G2Projective::read_encoded(&q.encoded()), Some(q));
        }
    }

    #[test]
    fn deterministic_and_input_sensitive() {
        let h = G1Hasher::new(b"test").unwrap();
        assert_eq!(h.hash(H2_SUFFIX, b"abc"), h.hash(H2_SUFFIX, b"abc"));
        assert_ne!(h.hash(H2_SUFFIX, b"abc"), h.hash(H2_SUFFIX, b"abd"));
        assert_ne!(h.hash(H2_SUFFIX, b""), h.hash(H2_SUFFIX, b"\0"));
        assert_eq!(h, G1Hasher::new(b"test").unwrap());
        assert_eq!(h.domain(), b"test");
    }

    #[test]
    fn oracles_and_deployments_are_separated() {
        let h = G1Hasher::new(b"test").unwrap();
        // different oracle suffix
        assert_ne!(
            h.hash(H2_SUFFIX, b"abc"),
            h.hash(b"/BBS-GENERATORS", b"abc")
        );
        // different deployment label
        let other = G1Hasher::new(b"test2").unwrap();
        assert_ne!(h.hash(H2_SUFFIX, b"abc"), other.hash(H2_SUFFIX, b"abc"));
        // (deployment, msg) framing: moving bytes across the boundary changes the output
        let ab = G1Hasher::new(b"ab").unwrap();
        let a = G1Hasher::new(b"a").unwrap();
        assert_ne!(ab.hash(H2_SUFFIX, b"c"), a.hash(H2_SUFFIX, b"bc"));
        // the empty deployment label is fine: the domain-separation tag is never empty
        assert!(!bool::from(
            G1Hasher::new(b"")
                .unwrap()
                .hash(H2_SUFFIX, b"")
                .is_identity()
        ));
    }

    #[test]
    fn hash_scalar_hashes_the_canonical_encoding() {
        let h = G1Hasher::new(b"test").unwrap();
        let s = Fr::from(77u64);
        assert_eq!(
            h.hash_scalar(H2_SUFFIX, &s),
            h.hash(H2_SUFFIX, &scalar_bytes(&s))
        );
        assert_ne!(
            h.hash_scalar(H2_SUFFIX, &s),
            h.hash_scalar(H2_SUFFIX, &(s + Fr::from(1u64)))
        );
    }

    #[test]
    fn generators_are_distinct_and_reproducible() {
        let h = G1Hasher::new(b"test").unwrap();
        let gens = h.generators(b"/BBS-GENERATORS", 4);
        assert_eq!(gens.len(), 4);
        for (i, g) in gens.iter().enumerate() {
            assert!(!bool::from(g.is_identity()));
            assert_ne!(*g, G1Projective::GENERATOR);
            for other in &gens[i + 1..] {
                assert_ne!(g, other);
            }
        }
        // prefix-stable: asking for fewer generators returns a prefix
        assert_eq!(h.generators(b"/BBS-GENERATORS", 2), gens[..2]);
        assert_ne!(h.generators(b"/MAC-GENERATORS", 1)[0], gens[0]);
        assert!(h.generators(b"/BBS-GENERATORS", 0).is_empty());
    }

    #[test]
    fn hasher_serialization_round_trips() {
        let h = G1Hasher::new(b"some deployment").unwrap();
        let back = G1Hasher::from_bytes(&h.to_bytes().unwrap()).unwrap();
        assert_eq!(h, back);
        assert_eq!(h.hash(H2_SUFFIX, b"x"), back.hash(H2_SUFFIX, b"x"));
    }

    /// The suite really is RFC 9380 `BLS12381G1_XMD:SHA-256_SSWU_RO_`: the vector for `msg = ""`
    /// of RFC 9380 Appendix J.9.1. The uncompressed encoding of a point other than the identity is
    /// `x ‖ y`, each big-endian, with the three flag bits zero.
    #[test]
    fn underlying_suite_matches_the_rfc_9380_vector() {
        let point = g1_suite(b"", b"QUUX-V01-CS02-with-BLS12381G1_XMD:SHA-256_SSWU_RO_");
        assert_eq!(
            hex(&G1Affine::from(point).to_uncompressed()),
            "052926add2207b76ca4fa57a8734416c8dc95e24501772c814278700eed6d1e4e8cf62d9c09db0fac349612b759e79a1\
             08ba738453bfed09cb546dbb0783dbb3a5f1f566ed67bb6be0e8c67e2e81a4cc68ee29813bb7994998f3eae0c9c6a265"
        );
    }

    /// The wrapper is the RFC suite under the tag `PCS-V1 ‖ suffix`, applied to the framed
    /// input with counter 0.
    #[test]
    fn wrapper_is_the_suite_on_the_framed_input() {
        let h = G1Hasher::new(b"kat").unwrap();
        let expected = g1_suite(&oracle_input(b"kat", 0, b"abc"), b"PCS-V1/H2");
        assert_eq!(h.hash(H2_SUFFIX, b"abc"), expected);
        // documented framing of the oracle input
        let mut framed = Vec::new();
        for (label, data) in [
            (&b"deployment"[..], &b"kat"[..]),
            (b"counter", &0u64.to_le_bytes()),
            (b"msg", b"abc"),
        ] {
            framed.extend_from_slice(&(label.len() as u64).to_le_bytes());
            framed.extend_from_slice(label);
            framed.extend_from_slice(&(data.len() as u64).to_le_bytes());
            framed.extend_from_slice(data);
        }
        assert_eq!(oracle_input(b"kat", 0, b"abc"), framed);
    }

    /// Known-answer regression vectors, computed once with this implementation and pinned (the
    /// two tests above tie them to the RFC suite). They are NOT vectors of an external
    /// specification.
    #[test]
    fn known_answers() {
        let h1 = G1Hasher::new(b"kat").unwrap();
        assert_eq!(
            hex(&h1.hash(H2_SUFFIX, b"abc").encoded()),
            "93e4d29ca70c01951ebbe6f9ed5da64549df24b4ad6ef6c75759271c6d392f0d\
             96e96b58df526358f497454ceb032da7"
        );
        assert_eq!(
            hex(&h1.hash_scalar(H2_SUFFIX, &Fr::from(1u64)).encoded()),
            "b08e3a408e7a86ba1b60a07bd688b6303a8d29a702f22a7e43e47b4128adff59\
             aece9b7c6448c38733b88646dededbd1"
        );
        let h2 = G2Hasher::new(b"kat").unwrap();
        assert_eq!(
            hex(&h2.hash(H2_SUFFIX, b"abc").encoded()),
            "89e60ec861d892acb0c8dcdb3ea414d476f6444cecc27942fad52a27544e9c00\
             2f60ced33d0b1024df48b0192525683f02dfdd657e5b4e1f55381b5aed626fa6\
             de8a13e7a0aa18aebc02a7439e7c306c50cccc65ba0fb1217c0bd193539674b7"
        );
    }
}
