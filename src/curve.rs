//! The scalar field, the groups and the pairing of the pairing-based instantiations: BLS12-381 as
//! implemented by `bls12_381_plus` (a fork of zkcrypto's `bls12_381`), behind the traits the rest
//! of the crate is written against.
//!
//! * [`ScalarField`]: `ff::PrimeField` (0.14) with the encodings and the sampler of this crate.
//! * [`PrimeGroup`]: `group::Group` (0.14) with the canonical encoding of the group and the
//!   ciphersuite identifier of relations over it ([`crate::sigma::ciphersuite`]).
//! * [`Pairing`]: the groups `G_1`, `G_2`, `G_T` over one scalar field and the multi-pairing.
//!   [`Bls12_381`] implements it.
//!
//! The rest of the crate names the curve only through these traits, except for the hash to the
//! curve ([`crate::hash::bls12_381`]) and IETF BBS ([`crate::pcreds::pairing::ietf`]). Another
//! implementation of zkcrypto's traits (zkcrypto's own `bls12_381`, should it encode `G_T` one
//! day) replaces `bls12_381_plus` by implementing these three traits.
//!
//! # Constant time
//!
//! `bls12_381_plus` states that "all operations are constant time unless explicitly noted":
//! scalar multiplication is double-and-add-always with constant-time selection, inversion is an
//! addition chain, and the pairing has no branch on its inputs. This crate does not use the
//! library's scalar multiplications on secrets. A product or a sum of products with a secret
//! scalar or point ([`PrimeGroup::mul_ct`], [`PrimeGroup::multi_scalar_mul`]) is this crate's
//! Straus method on the regular (Joye–Tunstall) recoding of the scalars, in windows of 5 bits
//! (`regular_straus`): every digit is odd, never zero, so no table entry is the identity, whose
//! coordinates are zero. The library's own `sum_of_products`, a Straus method whose zero
//! digits select the identity, ran measurably faster on sparse scalars than on dense ones on
//! Apple silicon without DIT (`benches/dudect.rs`, two fixed classes, |t| up to 30), and its
//! double-and-add-always costs 255 additions; the regular Straus method is 1.7 times faster than
//! the latter and slightly faster than the former. With the feature `constant-time` (on by
//! default), these multiplications and the pairing run with Arm's DIT set (side-channel-toolkit),
//! which makes the time of the arithmetic instructions independent of their operands and, on
//! Apple's M3 in the measurements of the GoFetch authors, turns off the data memory-dependent
//! prefetcher, which constant-time code cannot defend against by itself. `benches/dudect.rs`
//! screens the multiplications in `G_1` and `G_2`, the multi-scalar multiplication with sparse,
//! dense and random scalars, inversion and a pairing with a secret `G_1` input, and finds no
//! dependence of the running time on the secret (`docs/constant-time.md`, 2026-12-02).
//! Everything in this module is constant time in secret scalars and points except decoding,
//! whose inputs are public, [`Gt`]'s subgroup check, which runs on public input only, and
//! [`PrimeGroup::multi_scalar_mul_vartime`], which is for public scalars only.
//!
//! The regular Straus method needs points of the prime-order subgroup: for an even scalar it
//! computes `(p − k) · (−P)`, which is `k · P` only when `p · P` is the identity. BLS12-381's
//! curves have cofactors, so they hold other points, and `bls12_381_plus`'s types can represent
//! them. Every point that this crate multiplies by a secret is a generator, a hash to the curve, a
//! combination of such points or a received point that passed the subgroup check (decoding,
//! [`PrimeGroup::is_valid`], `admissible_key`). `tests/ct_valgrind.rs` runs these multiplications
//! and a pairing of secret points under Valgrind's Memcheck in CI, on x86-64 and AArch64
//! (`docs/constant-time.md`).
//!
//! With the feature `zeroize`, the constant-time multiplications wipe the recoded digits of the
//! scalars, their tables of multiples of the points and the entries they select before they
//! return. Without the feature `constant-time`, the computations on secrets may run in variable
//! time and the crate claims nothing about timing attacks: [`PrimeGroup::mul_ct`] is a
//! variable-time wNAF (`group::Wnaf`) and [`PrimeGroup::multi_scalar_mul`] is
//! [`PrimeGroup::multi_scalar_mul_vartime`]. These copy the scalars into heap buffers that they
//! do not wipe, even with `zeroize`: `group::Wnaf` keeps the wNAF form of the scalar, and
//! `sum_of_products_vartime` the pairs of scalars and points and the signed digits of the scalars.
//! Heap memory may then keep values derived from secret scalars after a proof.
//!
//! # Encodings
//!
//! The encodings are those that arkworks 0.6 writes for BLS12-381, which this crate used before,
//! byte for byte (the regression vectors of the test suite pin them):
//!
//! | value | bytes |
//! |---|---|
//! | a scalar in the wire format ([`ScalarField::write_le`]) | 32 bytes, little-endian, decoded only below `p` |
//! | a scalar in the codec of the sigma protocols ([`ScalarField::write_be`]) | 32 bytes, big-endian, decoded only below `p` |
//! | a `G_1` element | the compressed 48-byte encoding of `draft-irtf-cfrg-pairing-friendly-curves-15` §5.3 and §5.4 (ZCash format: the x-coordinate big-endian, the compression, infinity and sign flags in the three top bits of the first byte) |
//! | a `G_2` element | the compressed 96-byte encoding of the same sections (`x = x_0 + x_1 u` as `x_1 ‖ x_0`) |
//! | a `G_T` element | its 12 coordinates over `F_q` in the tower basis `F_{q^2} = F_q[u]/(u² + 1)`, `F_{q^6} = F_{q^2}[v]/(v³ − (u + 1))`, `F_{q^12} = F_{q^6}[w]/(w² − v)` (`c0.c0.c0, c0.c0.c1, …, c1.c2.c1`), each little-endian in 48 bytes: 576 bytes |
//!
//! Decoding validates: a point must be on the curve and in the subgroup of order `p` (the
//! decoders of `bls12_381_plus` check both), a coordinate or a scalar must be canonical, and a
//! `G_T` element must have order dividing `p` (checked here, `bls12_381_plus` checks only the
//! coordinates). The identity and the zero scalar decode: every non-degeneracy requirement of the
//! paper is a check of the verifier that needs it. Inside `ark-serialize` impls the modes are
//! arkworks': `Validate::Yes` runs every check, `Validate::No` skips the subgroup check
//! ([`PrimeGroup::read_encoded_unchecked`]) and `Valid::check` runs it afterwards
//! ([`PrimeGroup::is_valid`]), which is how `ark-serialize` decodes the items of a `Vec`.

use core::fmt::Debug;

use crate::wipe::Secret;
use ark_serialize::{Read, SerializationError, Validate, Write};
use bls12_381_plus::{G2Prepared, multi_miller_loop};
use group::Group as _;
use rand_core::{CryptoRng, RngCore};
use zeroize::Zeroize;

pub use bls12_381_plus::{G1Affine, G1Projective, G2Affine, G2Projective, Gt, Scalar};

use crate::sigma::ciphersuite::SIGMA_BLS12381;

// ---------------------------------------------------------------------------------------------
// The traits
// ---------------------------------------------------------------------------------------------

/// The scalar field `Z_p` of a prime-order group: `ff::PrimeField` with this crate's encodings.
pub trait ScalarField: ff::PrimeField + Zeroize {
    /// `N_s`: the length in bytes of an encoded scalar (32 for BLS12-381).
    const ENCODED_LEN: usize;

    /// Appends the canonical little-endian encoding, [`Self::ENCODED_LEN`] bytes: the wire format
    /// of a scalar ([`crate::serialization`]).
    fn write_le(&self, out: &mut Vec<u8>);

    /// Decodes exactly [`Self::ENCODED_LEN`] little-endian bytes, and `None` for any other length
    /// and for a value of `p` or more: one scalar has one encoding.
    fn read_le(bytes: &[u8]) -> Option<Self>;

    /// Appends `I2OSP(s, N_s)`, the big-endian encoding of the canonical representative: the codec
    /// of the sigma protocols (`draft-irtf-cfrg-sigma-protocols-04` §8.2.2).
    fn write_be(&self, out: &mut Vec<u8>);

    /// Decodes exactly [`Self::ENCODED_LEN`] big-endian bytes, strictly as [`Self::read_le`].
    fn read_be(bytes: &[u8]) -> Option<Self>;

    /// The integer that `bytes` encode little-endian, reduced modulo `p` (any length).
    fn reduce_le(bytes: &[u8]) -> Self;

    /// The integer that `bytes` encode big-endian, reduced modulo `p` (any length).
    fn reduce_be(bytes: &[u8]) -> Self {
        let le = Secret::new(bytes.iter().rev().copied().collect::<Vec<u8>>());
        Self::reduce_le(&le)
    }

    /// The order `p`, big-endian in [`Self::ENCODED_LEN`] bytes.
    fn modulus_be() -> Vec<u8>;

    /// The little-endian encoding as a vector.
    fn to_le_vec(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(Self::ENCODED_LEN);
        self.write_le(&mut out);
        out
    }

    /// The big-endian encoding as a vector.
    fn to_be_vec(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(Self::ENCODED_LEN);
        self.write_be(&mut out);
        out
    }

    /// A uniform element of `Z_p`, by exact rejection sampling: [`Self::ENCODED_LEN`] bytes from
    /// `rng` with the bits above the bit length of `p` cleared, drawn again while the value is `p`
    /// or more. For a uniform `rng` the output is exactly uniform. The number of draws depends
    /// only on the rejected values, never on the output.
    fn uniform<R: RngCore + CryptoRng + ?Sized>(rng: &mut R) -> Self {
        let bits = Self::NUM_BITS as usize;
        let mut buf = Secret::new(vec![0u8; Self::ENCODED_LEN]);
        loop {
            rng.fill_bytes(&mut buf);
            // clear the bits above the bit length of p (little-endian: the top of the last byte)
            let excess = 8 * Self::ENCODED_LEN - bits;
            if excess > 0 {
                let last = Self::ENCODED_LEN - 1;
                buf[last] &= 0xff >> excess;
            }
            if let Some(value) = Self::read_le(&buf) {
                return value;
            }
        }
    }
}

/// A prime-order group as the sigma protocols and the instantiations use it: `group::Group` with
/// the canonical encoding of the group and the ciphersuite identifier of relations over it.
///
/// The group law and the multiplication by a scalar are those of `group::Group`, written
/// additively (`g * x`), and constant time.
pub trait PrimeGroup: group::Group<Scalar: ScalarField> + Zeroize {
    /// `N_e`: the length in bytes of an encoded element (48, 96 and 576 for `G_1`, `G_2` and
    /// `G_T` of BLS12-381).
    const ENCODED_LEN: usize;

    /// The ciphersuite identifier of a relation over this group alone
    /// ([`crate::sigma::ciphersuite`]).
    const SUITE_ID: &'static str;

    /// Appends the canonical encoding (module docs), [`Self::ENCODED_LEN`] bytes.
    fn write_encoded(&self, out: &mut Vec<u8>);

    /// Decodes exactly [`Self::ENCODED_LEN`] bytes with full validation (module docs), and `None`
    /// for any other length and for an invalid encoding.
    fn read_encoded(bytes: &[u8]) -> Option<Self>;

    /// [`Self::read_encoded`] WITHOUT the subgroup check: a point of the curve (for `G_T`: an
    /// element of `F_{q^12}` with canonical coordinates), the decoder of `Validate::No`. The
    /// caller runs [`Self::is_valid`] before it trusts the value.
    fn read_encoded_unchecked(bytes: &[u8]) -> Option<Self>;

    /// Whether the element lies on the curve and in the subgroup of order `p` (for `G_T`: whether
    /// its order divides `p`). Every element that this crate decodes, hashes or computes is
    /// valid. The check is for values that a caller built with the unchecked constructors of
    /// `bls12_381_plus`: the public checks of the verifiers run it on every element they receive
    /// ([`crate::pcreds::pairing::base`]).
    fn is_valid(&self) -> bool;

    /// The canonical encoding as a vector.
    fn encoded(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(Self::ENCODED_LEN);
        self.write_encoded(&mut out);
        out
    }

    /// `g · x` for a uniform scalar `x` ([`ScalarField::uniform`]): a uniform element.
    fn uniform<R: RngCore + CryptoRng + ?Sized>(rng: &mut R) -> Self {
        Self::generator().mul_ct(&Self::Scalar::uniform(rng))
    }

    /// `self · scalar` in constant time: the running time and the memory accesses depend on
    /// neither the scalar nor the point. For every single product with a secret scalar or point
    /// (keys, tags, `BlindIssue`, `Unblind`, `ReRand`). The default is the group's `*`. `G_1`
    /// and `G_2` take the regular Straus method of one term with Arm's DIT set (module docs),
    /// and without the feature `constant-time` a variable-time wNAF, as
    /// [`Self::multi_scalar_mul`] does.
    ///
    /// `self` must be in the prime-order subgroup ([`Self::is_valid`]): for a point outside it
    /// the regular Straus method returns `k · P − p · P` for an even `k`, a wrong result that
    /// gives away the parity of `k` (module docs).
    fn mul_ct(&self, scalar: &Self::Scalar) -> Self {
        *self * scalar
    }

    /// `Σ_i scalars[i] · points[i]` in constant time: the running time and the memory accesses
    /// depend on the number of terms, never on the values of the scalars or the points. For every
    /// sum of products with a secret scalar (the provers' commitments, `PrepareIssue`,
    /// `BlindIssue`, `ReRand`). The default multiplies term by term. Without the feature
    /// `constant-time`, the implementations of this crate's groups take
    /// [`Self::multi_scalar_mul_vartime`] instead, faster and in variable time.
    ///
    /// `points` and `scalars` have one entry per term (a debug assertion checks the lengths).
    /// The points must be in the prime-order subgroup, as for [`Self::mul_ct`].
    fn multi_scalar_mul(points: &[Self], scalars: &[Self::Scalar]) -> Self {
        debug_assert_eq!(points.len(), scalars.len());
        points
            .iter()
            .zip(scalars)
            .map(|(point, scalar)| *point * scalar)
            .sum()
    }

    /// [`Self::multi_scalar_mul`] in VARIABLE time, and for public scalars and points only: the
    /// verifiers' recomputation of a commitment from the challenge and the responses. The default
    /// is the constant-time [`Self::multi_scalar_mul`].
    fn multi_scalar_mul_vartime(points: &[Self], scalars: &[Self::Scalar]) -> Self {
        Self::multi_scalar_mul(points, scalars)
    }
}

/// A pairing `e : G_1 × G_2 → G_T` of groups of prime order `p` with a common scalar field.
///
/// The types are markers: `E` stands for the curve, as in `PairingBackend<Bls12_381, …>`.
pub trait Pairing: 'static + Clone + Copy + Debug + Default + PartialEq + Eq + Send + Sync {
    /// The scalar field `Z_p`.
    type Scalar: ScalarField;
    /// The group `G_1`.
    type G1: PrimeGroup<Scalar = Self::Scalar>;
    /// The group `G_2`.
    type G2: PrimeGroup<Scalar = Self::Scalar>;
    /// The target group `G_T`.
    type Gt: PrimeGroup<Scalar = Self::Scalar>;

    /// The ciphersuite identifier of a relation of the pairing extension
    /// ([`crate::sigma::ciphersuite`]).
    const SUITE_ID: &'static str;

    /// `Σ_k e(P_k, Q_k)` (multiplicatively `∏_k e(P_k, Q_k)`) with one Miller loop per pair and
    /// ONE final exponentiation. The empty sum is the identity of `G_T`.
    fn multi_pairing(pairs: &[(Self::G1, Self::G2)]) -> Self::Gt;

    /// `e(P, Q)`.
    fn pairing(p: &Self::G1, q: &Self::G2) -> Self::Gt {
        Self::multi_pairing(&[(*p, *q)])
    }
}

// ---------------------------------------------------------------------------------------------
// BLS12-381
// ---------------------------------------------------------------------------------------------

/// The pairing of BLS12-381 (`bls12_381_plus`): the marker type of the pairing-based
/// instantiations, as in `PairingProtocol<Bls12_381, PS, DDH<G1Projective, G1Hasher>>`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Bls12_381;

/// `2^256 mod p` for the reduction of long inputs.
fn two_to_256() -> Scalar {
    let mut wide = [0u8; 64];
    wide[32] = 1;
    Scalar::from_bytes_wide(&wide)
}

impl ScalarField for Scalar {
    const ENCODED_LEN: usize = 32;

    fn write_le(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.to_le_bytes());
    }

    fn read_le(bytes: &[u8]) -> Option<Self> {
        let array: &[u8; 32] = bytes.try_into().ok()?;
        Option::from(Scalar::from_le_bytes(array))
    }

    fn write_be(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.to_be_bytes());
    }

    fn read_be(bytes: &[u8]) -> Option<Self> {
        let array: &[u8; 32] = bytes.try_into().ok()?;
        Option::from(Scalar::from_be_bytes(array))
    }

    fn reduce_le(bytes: &[u8]) -> Self {
        // Horner over 32-byte limbs from the most significant one: acc = acc · 2^256 + limb, each
        // limb (below 2^256) reduced by the 64-byte wide reduction.
        let mut wide = Secret::new([0u8; 64]);
        let mut acc = Scalar::ZERO;
        let shift = two_to_256();
        let limbs = bytes.len().div_ceil(32);
        for i in (0..limbs).rev() {
            let chunk = &bytes[32 * i..bytes.len().min(32 * (i + 1))];
            wide.fill(0);
            wide[..chunk.len()].copy_from_slice(chunk);
            acc = acc * shift + Scalar::from_bytes_wide(&wide);
        }
        acc
    }

    fn modulus_be() -> Vec<u8> {
        // p − 1 is the largest canonical value: p = (p − 1) + 1, with the carry by hand
        let mut be = (-Scalar::ONE).to_be_bytes();
        for byte in be.iter_mut().rev() {
            let (sum, carry) = byte.overflowing_add(1);
            *byte = sum;
            if !carry {
                break;
            }
        }
        be.to_vec()
    }
}

/// The scalar field's modulus `p` in little-endian 64-bit limbs (a unit test checks it).
const MODULUS_LIMBS: [u64; 4] = [
    0xffff_ffff_0000_0001,
    0x53bd_a402_fffe_5bfe,
    0x3339_d808_09a1_d805,
    0x73ed_a753_299d_7d48,
];

/// Bits per window of the constant-time multiplications ([`regular_straus`]).
const WINDOW_BITS: u32 = 5;

/// A scalar's regular recoding ([`regular_straus`]): `⌈255 / W⌉` signed odd digits of `W` bits,
/// least significant first, and whether the point is to be negated.
struct Recoded {
    digits: Vec<i8>,
    negate: subtle::Choice,
}

impl Zeroize for Recoded {
    fn zeroize(&mut self) {
        self.digits.zeroize();
        self.negate = subtle::Choice::from(0);
    }
}

/// The regular recoding (Joye–Tunstall) of `scalar` into `DIGITS = ⌈255 / W⌉` signed odd digits
/// of `W` bits, in constant time.
///
/// The recoding needs an odd integer. An odd scalar `k` is taken as it is; an even one is
/// replaced by the integer `p − k` (odd, as `p` is), for which the point is negated: `(p − k)
/// · (−P) = k · P`. Zero becomes `p` itself, whose product is the identity, with no special case.
/// An odd `k < 2^255` is then `Σ d_i 2^{W i}` with `d_i = (k mod 2^{W+1}) − 2^W`, odd in
/// `[−(2^W − 1), 2^W − 1]`, and `k ← (k − d_i) / 2^W = ⌊k / 2^W⌋ | 1` (`k − d_i` is `k` with its
/// low `W + 1` bits set to `1 0…0`), the top digit being the odd remainder, below `2^W`.
fn recode<const W: u32>(scalar: &Scalar) -> Recoded {
    use ff::PrimeField as _;
    use subtle::ConditionallySelectable as _;

    let bytes = Secret::new(scalar.to_le_bytes());
    let mut k = Secret::new([0u64; 4]);
    for (limb, chunk) in k.iter_mut().zip(bytes.as_chunks::<8>().0) {
        *limb = u64::from_le_bytes(*chunk);
    }
    let even = !scalar.is_odd();
    // p − k, with the borrow carried by hand
    let mut negated = Secret::new([0u64; 4]);
    let mut borrow = 0u64;
    for i in 0..4 {
        let (d, b1) = MODULUS_LIMBS[i].overflowing_sub(k[i]);
        let (d, b2) = d.overflowing_sub(borrow);
        negated[i] = d;
        borrow = u64::from(b1 | b2);
    }
    for i in 0..4 {
        k[i] = u64::conditional_select(&k[i], &negated[i], even);
    }

    let digits = 255usize.div_ceil(W as usize);
    let mut out = Recoded {
        digits: vec![0i8; digits],
        negate: even,
    };
    let modulus = (1u64 << (W + 1)) - 1;
    let half = 1i16 << W;
    for digit in out.digits.iter_mut().take(digits - 1) {
        // in [−(2^W − 1), 2^W − 1], which fits an i8 for W ≤ 7
        *digit = ((k[0] & modulus) as i16 - half) as i8;
        for i in 0..3 {
            k[i] = (k[i] >> W) | (k[i + 1] << (64 - W));
        }
        k[3] >>= W;
        k[0] |= 1;
    }
    out.digits[digits - 1] = k[0] as i8;
    out
}

/// `±T[(|d| − 1) / 2]` for a signed odd digit `d`: every entry of the table of odd multiples is
/// read, through `conditional_assign` with a `ct_eq` of the index, and the sign is a
/// conditional negation.
fn select_signed<G>(table: &[G], digit: i8, entry: &mut G)
where
    G: group::Group + subtle::ConditionallySelectable,
{
    use subtle::ConstantTimeEq as _;

    let negative = digit >> 7; // all ones for a negative digit
    let magnitude = ((digit ^ negative) - negative) as u8;
    let index = (magnitude - 1) >> 1;
    for (j, candidate) in table.iter().enumerate() {
        entry.conditional_assign(candidate, (j as u8).ct_eq(&index));
    }
    let negated = -*entry;
    entry.conditional_assign(&negated, subtle::Choice::from((negative & 1) as u8));
}

/// `Σ_i scalars[i] · points[i]` in constant time: Straus's method on the regular recoding of the
/// scalars ([`recode`], windows of [`WINDOW_BITS`] bits). [`PrimeGroup::mul_ct`] is its case of
/// one term, and [`PrimeGroup::multi_scalar_mul`] with the feature `constant-time` the general
/// case.
///
/// Every digit is odd, never zero, so for points of order `p` no table entry is the identity
/// (the accumulator still may be, when terms cancel): the arithmetic of `bls12_381_plus` takes a time
/// that depends on such operands on Apple silicon when Arm's DIT is not set, which
/// `benches/dudect.rs` measured on the library's own `sum_of_products`, a Straus method whose
/// zero digits select the identity (`docs/constant-time.md`). Each point has a table of its odd
/// multiples `P, 3P, …, (2^W − 1)P`, of the point negated for an even scalar. From the top digit
/// down, the accumulator is doubled `W` times and each term's `±T_i[(|d| − 1) / 2]` added, every
/// entry of every table read at every digit. The additions are `bls12_381_plus`'s complete
/// formulas. The sequence of operations and of memory accesses depends on the number of terms
/// only. The recodings, the tables (multiples of points that may be secret) and the selected
/// entries are wiped with the feature `zeroize`.
fn regular_straus<G>(points: &[G], scalars: &[Scalar]) -> G
where
    G: group::Group<Scalar = Scalar> + subtle::ConditionallySelectable + Zeroize,
{
    #[cfg(feature = "constant-time")]
    let _dit = side_channel_toolkit::dit::DitGuard::new();
    regular_straus_w::<G, WINDOW_BITS>(points, scalars)
}

/// [`regular_straus`] with windows of `W` bits (2 to 7).
fn regular_straus_w<G, const W: u32>(points: &[G], scalars: &[Scalar]) -> G
where
    G: group::Group<Scalar = Scalar> + subtle::ConditionallySelectable + Zeroize,
{
    let digits = 255usize.div_ceil(W as usize);
    let entries = 1usize << (W - 1);
    debug_assert_eq!(points.len(), scalars.len());
    if points.is_empty() {
        return G::identity();
    }

    let mut recoded = Secret::new(Vec::with_capacity(points.len()));
    let mut tables = Secret::new(Vec::with_capacity(points.len()));
    for (point, scalar) in points.iter().zip(scalars) {
        let r = recode::<W>(scalar);
        let negated = -*point;
        let base = G::conditional_select(point, &negated, r.negate);
        let double = base.double();
        let mut table = vec![base; entries];
        for i in 1..entries {
            table[i] = table[i - 1] + double;
        }
        tables.push(table);
        recoded.push(Secret::new(r));
    }

    let mut entry = Secret::new(G::identity());
    let mut acc = G::identity();
    for (n, (r, table)) in recoded.iter().zip(tables.iter()).enumerate() {
        select_signed(table, r.digits[digits - 1], &mut entry);
        acc = if n == 0 { *entry } else { acc + *entry };
    }
    for i in (0..digits - 1).rev() {
        for _ in 0..W {
            acc = acc.double();
        }
        for (r, table) in recoded.iter().zip(tables.iter()) {
            select_signed(table, r.digits[i], &mut entry);
            acc += *entry;
        }
    }
    acc
}

impl PrimeGroup for G1Projective {
    const ENCODED_LEN: usize = 48;
    const SUITE_ID: &'static str = SIGMA_BLS12381;

    fn mul_ct(&self, scalar: &Scalar) -> Self {
        if !cfg!(feature = "constant-time") {
            return group::Wnaf::new().scalar(scalar).base(*self);
        }
        regular_straus(core::slice::from_ref(self), core::slice::from_ref(scalar))
    }

    fn multi_scalar_mul(points: &[Self], scalars: &[Scalar]) -> Self {
        debug_assert_eq!(points.len(), scalars.len());
        if !cfg!(feature = "constant-time") {
            return Self::multi_scalar_mul_vartime(points, scalars);
        }
        regular_straus(points, scalars)
    }

    fn multi_scalar_mul_vartime(points: &[Self], scalars: &[Scalar]) -> Self {
        debug_assert_eq!(points.len(), scalars.len());
        // `sum_of_products_vartime` multiplies a single term in constant time
        match (points, scalars) {
            ([point], [scalar]) => group::Wnaf::new().scalar(scalar).base(*point),
            _ => Self::sum_of_products_vartime(points, scalars),
        }
    }

    fn write_encoded(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&G1Affine::from(self).to_compressed());
    }

    fn read_encoded(bytes: &[u8]) -> Option<Self> {
        let array: &[u8; 48] = bytes.try_into().ok()?;
        Option::<G1Affine>::from(G1Affine::from_compressed(array)).map(Self::from)
    }

    fn read_encoded_unchecked(bytes: &[u8]) -> Option<Self> {
        let array: &[u8; 48] = bytes.try_into().ok()?;
        Option::<G1Affine>::from(G1Affine::from_compressed_unchecked(array)).map(Self::from)
    }

    fn is_valid(&self) -> bool {
        let affine = G1Affine::from(self);
        bool::from(affine.is_on_curve() & affine.is_torsion_free())
    }
}

impl PrimeGroup for G2Projective {
    const ENCODED_LEN: usize = 96;
    const SUITE_ID: &'static str = suite_ids::GROUP_G2;

    fn mul_ct(&self, scalar: &Scalar) -> Self {
        if !cfg!(feature = "constant-time") {
            return group::Wnaf::new().scalar(scalar).base(*self);
        }
        regular_straus(core::slice::from_ref(self), core::slice::from_ref(scalar))
    }

    fn multi_scalar_mul(points: &[Self], scalars: &[Scalar]) -> Self {
        debug_assert_eq!(points.len(), scalars.len());
        if !cfg!(feature = "constant-time") {
            return Self::multi_scalar_mul_vartime(points, scalars);
        }
        regular_straus(points, scalars)
    }

    fn multi_scalar_mul_vartime(points: &[Self], scalars: &[Scalar]) -> Self {
        debug_assert_eq!(points.len(), scalars.len());
        match (points, scalars) {
            ([point], [scalar]) => group::Wnaf::new().scalar(scalar).base(*point),
            _ => Self::sum_of_products_vartime(points, scalars),
        }
    }

    fn write_encoded(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&G2Affine::from(self).to_compressed());
    }

    fn read_encoded(bytes: &[u8]) -> Option<Self> {
        let array: &[u8; 96] = bytes.try_into().ok()?;
        Option::<G2Affine>::from(G2Affine::from_compressed(array)).map(Self::from)
    }

    fn read_encoded_unchecked(bytes: &[u8]) -> Option<Self> {
        let array: &[u8; 96] = bytes.try_into().ok()?;
        Option::<G2Affine>::from(G2Affine::from_compressed_unchecked(array)).map(Self::from)
    }

    fn is_valid(&self) -> bool {
        let affine = G2Affine::from(self);
        bool::from(affine.is_on_curve() & affine.is_torsion_free())
    }
}

/// The length of one coordinate of a `G_T` element.
const FQ_LEN: usize = 48;

impl PrimeGroup for Gt {
    const ENCODED_LEN: usize = 12 * FQ_LEN;
    const SUITE_ID: &'static str = suite_ids::GROUP_GT;

    fn write_encoded(&self, out: &mut Vec<u8>) {
        // `to_bytes` writes the same 12 coordinates in the same order, each big-endian
        for coordinate in self.to_bytes().as_chunks::<FQ_LEN>().0 {
            out.extend(coordinate.iter().rev());
        }
    }

    fn read_encoded(bytes: &[u8]) -> Option<Self> {
        Self::read_encoded_unchecked(bytes).filter(PrimeGroup::is_valid)
    }

    fn read_encoded_unchecked(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != Self::ENCODED_LEN {
            return None;
        }
        let mut be = [0u8; 12 * FQ_LEN];
        for (dst, src) in be
            .as_chunks_mut::<FQ_LEN>()
            .0
            .iter_mut()
            .zip(bytes.as_chunks::<FQ_LEN>().0)
        {
            for (d, s) in dst.iter_mut().zip(src.iter().rev()) {
                *d = *s;
            }
        }
        Option::<Gt>::from(Gt::from_bytes(&be))
    }

    fn is_valid(&self) -> bool {
        // the order of the element divides p: x^(p−1) · x = 1, additively (p − 1)·x + x = 0. The
        // zero of F_{q^12} and every element outside the subgroup of order p fail
        bool::from((*self * (-Scalar::ONE) + *self).is_identity())
    }
}

/// The ciphersuite identifiers of the groups `G_2` and `G_T` and of the pairing, spelled out
/// (`concat!` takes literals only). A unit test ties them to the prefixes.
mod suite_ids {
    pub(super) const GROUP_G2: &str = "pcs-sigma-group_Shake128_BLS12381G2";
    pub(super) const GROUP_GT: &str = "pcs-sigma-group_Shake128_BLS12381GT";
    pub(super) const PAIRING: &str = "pcs-sigma-pairing_Shake128_BLS12381";
}

impl Pairing for Bls12_381 {
    type Scalar = Scalar;
    type G1 = G1Projective;
    type G2 = G2Projective;
    type Gt = Gt;

    const SUITE_ID: &'static str = suite_ids::PAIRING;

    fn multi_pairing(pairs: &[(G1Projective, G2Projective)]) -> Gt {
        // a pairing may take a secret (the holder's check of its credential): Arm's DIT, with the
        // feature `constant-time` (module docs)
        #[cfg(feature = "constant-time")]
        let _dit = side_channel_toolkit::dit::DitGuard::new();
        let g1: Vec<G1Projective> = pairs.iter().map(|(p, _)| *p).collect();
        let mut g1_affine = vec![G1Affine::identity(); g1.len()];
        G1Projective::batch_normalize(&g1, &mut g1_affine);
        let g2: Vec<G2Prepared> = pairs
            .iter()
            .map(|(_, q)| G2Prepared::from(G2Affine::from(q)))
            .collect();
        let terms: Vec<(&G1Affine, &G2Prepared)> = g1_affine.iter().zip(g2.iter()).collect();
        multi_miller_loop(&terms).final_exponentiation()
    }
}

// ---------------------------------------------------------------------------------------------
// Scalars and elements with the wire format
// ---------------------------------------------------------------------------------------------

/// A scalar with the wire format of this crate (`ark-serialize` impls: 32 bytes little-endian,
/// canonical): the user key `usk`, the evaluation points and the issuance randomness `τ` of the
/// pairing-based backend ([`crate::pcreds::pairing::PairingBackend`]), which the generic protocol
/// layer encodes with `ark-serialize` (neither the trait nor the scalar type is this crate's, so
/// the scalar cannot implement it itself). `.0` is the scalar.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Zeroize)]
pub struct WireScalar<F>(pub F);

/// A group element with the wire format of this crate (`ark-serialize` impls: its canonical
/// encoding, decoded with full validation): the tags of the pairing-based backend, as
/// [`WireScalar`] for scalars. `.0` is the element.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Zeroize)]
pub struct WireElement<G>(pub G);

crate::serialization::canonical_fields!([F: ScalarField] WireScalar<F> (scalar));
crate::serialization::canonical_fields!([G: PrimeGroup] WireElement<G> (element));

// ---------------------------------------------------------------------------------------------
// The canonical encoding inside `CanonicalSerialize` impls
// ---------------------------------------------------------------------------------------------

/// Writes the canonical encoding of a group element to an `ark-serialize` writer: the wire
/// format of an element inside a protocol object ([`crate::serialization`]).
///
/// # Errors
/// The writer's error.
pub(crate) fn write_element<G: PrimeGroup, W: Write>(
    element: &G,
    mut writer: W,
) -> Result<(), SerializationError> {
    writer.write_all(&element.encoded())?;
    Ok(())
}

/// Reads one group element from an `ark-serialize` reader: with full validation for
/// `Validate::Yes`, without the subgroup check for `Validate::No` (module docs).
///
/// # Errors
/// [`SerializationError::InvalidData`] for an invalid encoding, and the reader's error.
pub(crate) fn read_element<G: PrimeGroup, R: Read>(
    mut reader: R,
    validate: Validate,
) -> Result<G, SerializationError> {
    let mut buf = vec![0u8; G::ENCODED_LEN];
    reader.read_exact(&mut buf)?;
    match validate {
        Validate::Yes => G::read_encoded(&buf),
        Validate::No => G::read_encoded_unchecked(&buf),
    }
    .ok_or(SerializationError::InvalidData)
}

/// Writes the little-endian encoding of a scalar to an `ark-serialize` writer (the buffer is
/// wiped: the scalar may be secret).
///
/// # Errors
/// The writer's error.
pub(crate) fn write_scalar<F: ScalarField, W: Write>(
    scalar: &F,
    mut writer: W,
) -> Result<(), SerializationError> {
    let bytes = Secret::new(scalar.to_le_vec());
    writer.write_all(&bytes)?;
    Ok(())
}

/// Reads one canonical little-endian scalar from an `ark-serialize` reader.
///
/// # Errors
/// [`SerializationError::InvalidData`] for a value of `p` or more, and the reader's error.
pub(crate) fn read_scalar<F: ScalarField, R: Read>(mut reader: R) -> Result<F, SerializationError> {
    let mut buf = Secret::new(vec![0u8; F::ENCODED_LEN]);
    reader.read_exact(&mut buf)?;
    F::read_le(&buf).ok_or(SerializationError::InvalidData)
}

/// The encoded length of the group element `_element` (for `serialized_size`).
pub(crate) fn element_size<G: PrimeGroup>(_element: &G) -> usize {
    G::ENCODED_LEN
}

/// The encoded length of the scalar `_scalar` (for `serialized_size`).
pub(crate) fn scalar_size<F: ScalarField>(_scalar: &F) -> usize {
    F::ENCODED_LEN
}

#[cfg(test)]
mod tests {
    use ff::Field as _;
    use rand::{SeedableRng, rngs::StdRng};

    use super::*;
    use crate::sigma::ciphersuite::{GROUP_PREFIX, PAIRING_PREFIX};

    #[test]
    fn suite_identifiers_are_the_prefixes_with_the_group_names() {
        assert_eq!(G1Projective::SUITE_ID, SIGMA_BLS12381);
        assert_eq!(G2Projective::SUITE_ID, format!("{GROUP_PREFIX}BLS12381G2"));
        assert_eq!(
            <Gt as PrimeGroup>::SUITE_ID,
            format!("{GROUP_PREFIX}BLS12381GT")
        );
        assert_eq!(
            <Bls12_381 as Pairing>::SUITE_ID,
            format!("{PAIRING_PREFIX}BLS12381")
        );
    }

    #[test]
    fn scalar_encodings_are_strict_and_agree() {
        let mut rng = StdRng::seed_from_u64(1);
        for _ in 0..32 {
            let x = Scalar::uniform(&mut rng);
            let le = x.to_le_vec();
            let be = x.to_be_vec();
            assert_eq!(le.iter().rev().copied().collect::<Vec<u8>>(), be);
            assert_eq!(Scalar::read_le(&le), Some(x));
            assert_eq!(Scalar::read_be(&be), Some(x));
            assert_eq!(Scalar::reduce_le(&le), x);
            assert_eq!(Scalar::reduce_be(&be), x);
        }
        let p = Scalar::modulus_be();
        assert_eq!(
            p.iter().map(|b| format!("{b:02x}")).collect::<String>(),
            "73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001"
        );
        assert_eq!(Scalar::read_be(&p), None);
        assert_eq!(Scalar::reduce_be(&p), Scalar::ZERO);
        assert_eq!(Scalar::read_le(&[0xff; 32]), None);
        assert_eq!(Scalar::read_le(&[0; 31]), None);
        assert_eq!(Scalar::read_le(&[0; 33]), None);
        // long inputs: 2^512 + 5 reduces like the integer
        let mut long = vec![0u8; 65];
        long[0] = 5;
        long[64] = 1;
        let two_512 = two_to_256() * two_to_256();
        assert_eq!(Scalar::reduce_le(&long), two_512 + Scalar::from(5u64));
        assert_eq!(Scalar::reduce_le(&[]), Scalar::ZERO);
    }

    #[test]
    fn uniform_scalars_are_canonical_and_vary() {
        let mut rng = StdRng::seed_from_u64(2);
        let a = Scalar::uniform(&mut rng);
        let b = Scalar::uniform(&mut rng);
        assert_ne!(a, b);
        assert_eq!(Scalar::read_le(&a.to_le_vec()), Some(a));
    }

    #[test]
    fn group_encodings_round_trip_and_validate() {
        let mut rng = StdRng::seed_from_u64(3);
        let p = G1Projective::uniform(&mut rng);
        let q = G2Projective::uniform(&mut rng);
        let t = Bls12_381::pairing(&p, &q);
        assert_eq!(p.encoded().len(), 48);
        assert_eq!(q.encoded().len(), 96);
        assert_eq!(t.encoded().len(), 576);
        assert_eq!(G1Projective::read_encoded(&p.encoded()), Some(p));
        assert_eq!(G2Projective::read_encoded(&q.encoded()), Some(q));
        assert_eq!(Gt::read_encoded(&t.encoded()), Some(t));
        // the identities
        assert_eq!(G1Projective::IDENTITY.encoded()[0], 0xc0);
        assert_eq!(
            G1Projective::read_encoded(&G1Projective::IDENTITY.encoded()),
            Some(G1Projective::IDENTITY)
        );
        let one = Gt::IDENTITY.encoded();
        assert!(one[0] == 1 && one[1..].iter().all(|b| *b == 0));
        assert_eq!(Gt::read_encoded(&one), Some(Gt::IDENTITY));
        // wrong lengths and invalid encodings
        assert_eq!(G1Projective::read_encoded(&p.encoded()[1..]), None);
        assert_eq!(G1Projective::read_encoded(&[0u8; 48]), None);
        assert_eq!(Gt::read_encoded(&[0u8; 576]), None);
        // an element of F_{q^12} outside the subgroup of order p: 2 (the coordinate c0.c0.c0 = 2),
        // which only the unchecked decoder takes
        let mut two = vec![0u8; 576];
        two[0] = 2;
        assert_eq!(Gt::read_encoded(&two), None);
        let unchecked = Gt::read_encoded_unchecked(&two).unwrap();
        assert!(!unchecked.is_valid());
        // a point of E(F_q) of order 3, (0, ±2): on the curve, outside G_1
        let mut p3 = [0u8; 48];
        p3[0] = 0x80;
        assert_eq!(G1Projective::read_encoded(&p3), None);
        let p3 = G1Projective::read_encoded_unchecked(&p3).unwrap();
        assert!(!p3.is_valid() && bool::from((p3 + p3 + p3).is_identity()));
    }

    /// [`MODULUS_LIMBS`] is the scalar field's modulus: `p − 1` is the largest scalar.
    #[test]
    fn the_modulus_limbs_are_the_scalar_fields_modulus() {
        let mut be = Vec::new();
        for limb in MODULUS_LIMBS.iter().rev() {
            be.extend(limb.to_be_bytes());
        }
        assert_eq!(be, Scalar::modulus_be());
    }

    /// The regular recoding: every digit odd and of at most `W` bits, and `Σ d_i 2^{W i}` the
    /// scalar if it is odd and `p − k` (with the point negated) if it is even, `p` for zero,
    /// for windows of 2 to 7 bits.
    #[test]
    fn the_regular_recoding_has_odd_digits_and_sums_to_the_scalar() {
        fn check<const W: u32>(scalars: &[Scalar]) {
            let base = Scalar::from(1u64 << W);
            for k in scalars {
                let r = recode::<W>(k);
                assert_eq!(r.digits.len(), 255usize.div_ceil(W as usize));
                let mut sum = Scalar::ZERO;
                for &d in r.digits.iter().rev() {
                    assert!(
                        d % 2 != 0 && i32::from(d).abs() < 1 << W,
                        "digit {d} of W = {W}"
                    );
                    let d = if d < 0 {
                        -Scalar::from(u64::from(d.unsigned_abs()))
                    } else {
                        Scalar::from(d as u64)
                    };
                    sum = sum * base + d;
                }
                let even = !bool::from(ff::PrimeField::is_odd(k));
                assert_eq!(bool::from(r.negate), even);
                // p − k is −k modulo p (p for k = 0, which is 0)
                assert_eq!(sum, if even { -*k } else { *k }, "W = {W}");
            }
        }
        let mut rng = StdRng::seed_from_u64(11);
        let mut scalars = vec![
            Scalar::ZERO,
            Scalar::ONE,
            -Scalar::ONE,
            -Scalar::from(2u64),
            Scalar::from(2u64),
        ];
        scalars.extend((0..64).map(|_| Scalar::uniform(&mut rng)));
        check::<2>(&scalars);
        check::<3>(&scalars);
        check::<4>(&scalars);
        check::<5>(&scalars);
        check::<6>(&scalars);
        check::<7>(&scalars);
    }

    /// [`regular_straus_w`] is the sum of the products at every window size, with the identity,
    /// zero, one, minus one and equal points among the terms.
    #[test]
    fn the_regular_straus_method_is_the_sum_of_the_products_at_every_window() {
        fn check<G: PrimeGroup<Scalar = Scalar> + subtle::ConditionallySelectable>(
            rng: &mut StdRng,
        ) {
            for n in [1usize, 2, 3, 5] {
                let mut points: Vec<G> = (0..n).map(|_| G::uniform(rng)).collect();
                let mut scalars: Vec<Scalar> = (0..n).map(|_| Scalar::uniform(rng)).collect();
                if n >= 3 {
                    points[0] = G::identity();
                    points[2] = points[1];
                    scalars[1] = -Scalar::ONE;
                }
                if n == 5 {
                    scalars[3] = Scalar::ZERO;
                    scalars[4] = Scalar::ONE;
                }
                let sum: G = points.iter().zip(&scalars).map(|(p, s)| *p * s).sum();
                assert_eq!(regular_straus_w::<G, 2>(&points, &scalars), sum);
                assert_eq!(regular_straus_w::<G, 3>(&points, &scalars), sum);
                assert_eq!(regular_straus_w::<G, 4>(&points, &scalars), sum);
                assert_eq!(regular_straus_w::<G, 5>(&points, &scalars), sum);
                assert_eq!(regular_straus_w::<G, 6>(&points, &scalars), sum);
                assert_eq!(regular_straus_w::<G, 7>(&points, &scalars), sum);
            }
        }
        let mut rng = StdRng::seed_from_u64(13);
        check::<G1Projective>(&mut rng);
        check::<G2Projective>(&mut rng);
    }

    /// [`PrimeGroup::mul_ct`] (the regular Straus method in `G_1` and `G_2`, the default `*` in
    /// `G_T`) is the group's `*`: at the edges of the windows (0, 1, −1, every one-digit scalar,
    /// 2^254 and 2^254 − 1, a scalar of all-ones nibbles below p), at the identity and at
    /// uniform points and scalars.
    #[test]
    fn constant_time_multiplication_is_the_groups_multiplication() {
        fn check<G: PrimeGroup>(rng: &mut StdRng) {
            let two_254 = (0..254).fold(G::Scalar::ONE, |acc, _| acc.double());
            let mut scalars = vec![
                G::Scalar::ZERO,
                G::Scalar::ONE,
                -G::Scalar::ONE,
                two_254,
                two_254 - G::Scalar::ONE,
                // 0x0fff…ff (63 nibbles of 15 under a zero nibble): every window's last entry
                (0..252).fold(G::Scalar::ZERO, |acc, _| acc.double() + G::Scalar::ONE),
            ];
            scalars.extend((2..16u64).map(G::Scalar::from));
            scalars.extend((0..16).map(|_| G::Scalar::uniform(rng)));
            let mut points = vec![G::identity(), G::generator()];
            points.extend((0..4).map(|_| G::uniform(rng)));
            for point in &points {
                for scalar in &scalars {
                    assert_eq!(point.mul_ct(scalar), *point * scalar);
                }
            }
        }
        let mut rng = StdRng::seed_from_u64(9);
        check::<G1Projective>(&mut rng);
        check::<G2Projective>(&mut rng);
        check::<Gt>(&mut rng);
    }

    /// Both multi-scalar multiplications are the sum of the products, for lengths up to 200 terms,
    /// around the 128 terms from which the library's variable-time `sum_of_products_vartime`
    /// switches to Pippenger, with the identity, `0` and `±1` among the inputs. `G_T` takes the
    /// default methods.
    #[test]
    fn multi_scalar_multiplication_is_the_sum_of_the_products() {
        fn check<G: PrimeGroup>(lengths: &[usize], rng: &mut StdRng) {
            for &n in lengths {
                let mut points: Vec<G> = (0..n).map(|_| G::uniform(rng)).collect();
                let mut scalars: Vec<G::Scalar> = (0..n).map(|_| G::Scalar::uniform(rng)).collect();
                if n >= 4 {
                    points[0] = G::identity();
                    scalars[1] = G::Scalar::ZERO;
                    scalars[2] = G::Scalar::ONE;
                    scalars[3] = -G::Scalar::ONE;
                }
                let sum: G = points.iter().zip(&scalars).map(|(p, s)| *p * s).sum();
                assert_eq!(G::multi_scalar_mul(&points, &scalars), sum, "{n} terms");
                assert_eq!(
                    G::multi_scalar_mul_vartime(&points, &scalars),
                    sum,
                    "{n} terms"
                );
            }
        }
        let mut rng = StdRng::seed_from_u64(5);
        let lengths = [0, 1, 2, 3, 4, 5, 63, 64, 65, 127, 128, 129, 200];
        check::<G1Projective>(&lengths, &mut rng);
        check::<G2Projective>(&[0, 1, 2, 4, 65, 129], &mut rng);
        check::<Gt>(&[0, 1, 2, 4], &mut rng);
    }

    #[test]
    fn the_multi_pairing_is_bilinear_and_sums() {
        let mut rng = StdRng::seed_from_u64(4);
        let (a, b) = (Scalar::uniform(&mut rng), Scalar::uniform(&mut rng));
        let (g1, g2) = (G1Projective::GENERATOR, G2Projective::GENERATOR);
        let e = Bls12_381::pairing(&g1, &g2);
        assert_eq!(Bls12_381::pairing(&(g1 * a), &(g2 * b)), e * (a * b));
        assert_eq!(
            Bls12_381::multi_pairing(&[(g1 * a, g2), (g1, g2 * b)]),
            e * (a + b)
        );
        assert_eq!(Bls12_381::multi_pairing(&[]), Gt::IDENTITY);
        assert_eq!(
            Bls12_381::multi_pairing(&[(G1Projective::IDENTITY, g2)]),
            Gt::IDENTITY
        );
        assert!(!bool::from(e.is_identity()));
    }
}
