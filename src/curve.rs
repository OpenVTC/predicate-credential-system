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
//! addition chain, and the pairing has no branch on its inputs. This crate multiplies by a
//! secret scalar through [`PrimeGroup::mul_ct`] instead of `*`: a fixed window of 4 bits whose
//! table of 16 multiples is read in full with a constant-time selection at every window, about
//! 1.6 times faster than the library's double-and-add-always in `G_1` and `G_2`, with the same
//! result. A sum of products `Σ x_i · P_i`
//! of two or more terms ([`PrimeGroup::multi_scalar_mul`]) is the library's `sum_of_products`, a
//! Straus method (from `elliptic-curve-tools` 0.4) with signed digits in windows of 5 bits that
//! reads every entry of its tables with a constant-time selection. From 128 terms on,
//! `sum_of_products` switches to a Pippenger method that branches on the digits of the scalars,
//! so this crate hands it at most 64 terms at a time. `benches/dudect.rs` screens multiplication
//! and the multi-scalar multiplication in `G_1` and `G_2`, inversion and a pairing with a secret
//! `G_1` input, and finds no dependence of the running time on the secret, except intermittent
//! flags of the sum of four terms in `G_1` on an Apple M4 when Arm's DIT is not set
//! (`docs/constant-time.md`, screened again on 2026-12-02). Everything in this
//! module is constant time in secret scalars and points except decoding, whose inputs are public,
//! [`Gt`]'s subgroup check, which runs on public input only, and
//! [`PrimeGroup::multi_scalar_mul_vartime`], which is for public scalars only.
//!
//! With the feature `constant-time` (on by default), the multi-scalar multiplication wipes the
//! signed digits it derives from the scalars, and clears its tables of multiples of the points,
//! before it returns (`elliptic-curve-tools` 0.4.0, which `bls12_381_plus` 0.10.1 takes). Without
//! the feature, [`PrimeGroup::multi_scalar_mul`] is [`PrimeGroup::multi_scalar_mul_vartime`],
//! which copies the scalars into heap buffers that it does not wipe: `sum_of_products_vartime`
//! copies the pairs of scalars and points and the signed digits of the scalars, and `group::Wnaf`
//! (a single term) the wNAF form of the scalar. Heap memory may then keep values derived from
//! secret scalars after a proof.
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
    /// and `G_2` take a fixed window of 4 bits (module docs), and without the feature
    /// `constant-time` a variable-time wNAF, as [`Self::multi_scalar_mul`] does.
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

/// Bits per window of [`mul_fixed_window`].
const WINDOW_BITS: u32 = 4;

/// Digits of the regular recoding of [`mul_fixed_window`]: a scalar below `2^255` in 64 signed
/// digits of 4 bits.
const DIGITS: usize = 64;

/// `point · scalar` with a fixed window of [`WINDOW_BITS`] bits, in constant time
/// ([`PrimeGroup::mul_ct`]).
///
/// The scalar is recoded regularly (Joye–Tunstall): an odd `k < 2^255` is `Σ d_i 16^i` with 64
/// digits `d_i`, each odd in `[−15, 15]`, by `d_i = (k mod 32) − 16`, `k ← ⌊k / 16⌋ | 1` (the
/// top digit is the odd remainder in `[1, 7]`). No digit is zero, so no table entry is the
/// identity, and every addition of the evaluation has a point of order `p` on both sides for a
/// point of order `p`: the identity, a value of the secret digits, never enters the arithmetic,
/// whose timing on some processors depends on such operands when Arm's DIT is not set
/// (`benches/dudect.rs` flagged a table with the identity as its digit 0). An even scalar `k`
/// is computed as `−((p − k) · P)`, `p − k` being odd, and `0` as `1 · P` replaced by the
/// identity at the end, both by constant-time selection.
///
/// The table holds the odd multiples `P, 3P, …, 15P`. From the top digit down, the accumulator
/// is doubled four times and `±T[(|d| − 1) / 2]` added: every entry is read at every digit
/// through `conditional_assign` with a `ct_eq` of the index, and the sign is a conditional
/// negation. The additions are `bls12_381_plus`'s complete formulas. The sequence of operations
/// and of memory accesses is the same for every scalar and point. The scalar, its digits, the
/// selected entries and the table (multiples of a point that may be secret) are wiped with the
/// feature `zeroize`.
fn mul_fixed_window<G>(point: &G, scalar: &Scalar) -> G
where
    G: group::Group<Scalar = Scalar> + subtle::ConditionallySelectable + Zeroize,
{
    use ff::{Field as _, PrimeField as _};
    use subtle::{ConditionallySelectable as _, ConstantTimeEq as _};

    const ENTRIES: usize = 1 << (WINDOW_BITS - 1);

    // An odd scalar: k, or p − k for an even k, or 1 for k = 0.
    let is_even = !scalar.is_odd();
    let mut odd = Secret::new(Scalar::conditional_select(scalar, &-*scalar, is_even));
    let is_zero = odd.is_zero();
    *odd = Scalar::conditional_select(&odd, &Scalar::ONE, is_zero);

    // Its 64 signed odd digits.
    let bytes = Secret::new(odd.to_le_bytes());
    let mut limbs = Secret::new([0u64; 4]);
    for (limb, chunk) in limbs.iter_mut().zip(bytes.as_chunks::<8>().0) {
        *limb = u64::from_le_bytes(*chunk);
    }
    let mut digits = Secret::new([0i8; DIGITS]);
    for digit in digits.iter_mut().take(DIGITS - 1) {
        // d = (k mod 32) − 16, in [−15, 15] and odd as k is odd
        *digit = (limbs[0] & 0x1f) as i8 - 16;
        // k ← (k − d) / 16 = ⌊k / 16⌋ | 1: k − d is k with its low 5 bits set to 10000
        for i in 0..3 {
            limbs[i] = (limbs[i] >> WINDOW_BITS) | (limbs[i + 1] << (64 - WINDOW_BITS));
        }
        limbs[3] >>= WINDOW_BITS;
        limbs[0] |= 1;
    }
    // the remainder: k < 2^255 leaves ⌊k / 16^63⌋ | 1 ≤ 7
    digits[DIGITS - 1] = limbs[0] as i8;

    // P, 3P, …, 15P
    let double = Secret::new(point.double());
    let mut table = Secret::new([*point; ENTRIES]);
    for i in 1..ENTRIES {
        table[i] = table[i - 1] + *double;
    }

    let mut entry = Secret::new(G::identity());
    let select = |digit: i8, entry: &mut G| {
        let negative = digit >> 7; // all ones for a negative digit
        let magnitude = ((digit ^ negative) - negative) as u8;
        let index = (magnitude - 1) >> 1;
        for (j, candidate) in table.iter().enumerate() {
            entry.conditional_assign(candidate, (j as u8).ct_eq(&index));
        }
        let negated = -*entry;
        entry.conditional_assign(&negated, subtle::Choice::from((negative & 1) as u8));
    };
    select(digits[DIGITS - 1], &mut entry);
    let mut acc = *entry;
    for &digit in digits.iter().rev().skip(1) {
        for _ in 0..WINDOW_BITS {
            acc = acc.double();
        }
        select(digit, &mut entry);
        acc += *entry;
    }
    let negated = -acc;
    acc.conditional_assign(&negated, is_even);
    G::conditional_select(&acc, &G::identity(), is_zero)
}

/// The most terms that one call of `bls12_381_plus`'s `sum_of_products` gets. Below 128 terms it
/// is a constant-time Straus method, from 128 on a Pippenger method that branches on the digits
/// of the scalars, so [`PrimeGroup::multi_scalar_mul`] cuts longer sums into pieces of this size.
const CT_MSM_TERMS: usize = 64;

impl PrimeGroup for G1Projective {
    const ENCODED_LEN: usize = 48;
    const SUITE_ID: &'static str = SIGMA_BLS12381;

    fn mul_ct(&self, scalar: &Scalar) -> Self {
        if !cfg!(feature = "constant-time") {
            return group::Wnaf::new().scalar(scalar).base(*self);
        }
        mul_fixed_window(self, scalar)
    }

    fn multi_scalar_mul(points: &[Self], scalars: &[Scalar]) -> Self {
        debug_assert_eq!(points.len(), scalars.len());
        if !cfg!(feature = "constant-time") {
            return Self::multi_scalar_mul_vartime(points, scalars);
        }
        points
            .chunks(CT_MSM_TERMS)
            .zip(scalars.chunks(CT_MSM_TERMS))
            .map(|(points, scalars)| Self::sum_of_products(points, scalars))
            .sum()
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
        mul_fixed_window(self, scalar)
    }

    fn multi_scalar_mul(points: &[Self], scalars: &[Scalar]) -> Self {
        debug_assert_eq!(points.len(), scalars.len());
        if !cfg!(feature = "constant-time") {
            return Self::multi_scalar_mul_vartime(points, scalars);
        }
        points
            .chunks(CT_MSM_TERMS)
            .zip(scalars.chunks(CT_MSM_TERMS))
            .map(|(points, scalars)| Self::sum_of_products(points, scalars))
            .sum()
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

    /// Both multi-scalar multiplications are the sum of the products, for lengths around the
    /// pieces of 64 terms of the constant-time one and around the 128 terms from which
    /// `sum_of_products` would switch to Pippenger, with the identity, `0` and `±1` among the
    /// inputs. `G_T` takes the default methods.
    /// [`PrimeGroup::mul_ct`] (the fixed window of 4 bits in `G_1` and `G_2`, the default `*` in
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
