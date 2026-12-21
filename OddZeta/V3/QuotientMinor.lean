module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientOrbit
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientMinor · v3.0.0

Uniform quotients §4.3, the local polynomial obstruction. In the odd case
the logarithmic derivative X∂−n reduces both multiplicities. Its result is
a scalar multiple of the even polynomial (X²−1)^(m−1). This gives an
alternative to the sparse Vandermonde argument.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Minor

open Polynomial

variable {F : Type*} [Field F]

/-- Product of the two local divisors, in monic normalization. -/
def pair (F : Type*) [Field F] (u v : ℕ) : F[X] :=
  (X - C (-1)) ^ u * (X - C 1) ^ v

/-- The normalized product is monic. -/
theorem pair_monic (u v : ℕ) : (pair F u v).Monic :=
  ((monic_X_sub_C _).pow _).mul ((monic_X_sub_C _).pow _)

/-- Degree of the paired constraints. -/
theorem pair_degree (u v : ℕ) : (pair F u v).natDegree = u + v := by
  rw [pair, natDegree_mul ((monic_X_sub_C _).pow _).ne_zero ((monic_X_sub_C _).pow _).ne_zero,
    natDegree_pow, natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C, mul_one, mul_one]

/-- The first coefficient below the leading one measures the imbalance of the two powers. -/
theorem pair_next (u v : ℕ) : (pair F u v).nextCoeff = (u : F) - v := by
  rw [pair, ((monic_X_sub_C _).pow u).nextCoeff_mul ((monic_X_sub_C _).pow v),
    (monic_X_sub_C _).nextCoeff_pow, (monic_X_sub_C _).nextCoeff_pow,
    nextCoeff_X_sub_C, nextCoeff_X_sub_C]
  simp [nsmul_eq_mul, sub_eq_add_neg]

/-- Both divisibilities combine when the two residues are distinct. -/
theorem pair_dvd {u v : ℕ} {P : F[X]} (h2 : (2 : F) ≠ 0)
    (hp : (X - C (-1)) ^ u ∣ P) (hm : (X - C 1) ^ v ∣ P) : pair F u v ∣ P := by
  have h : IsUnit ((-1 : F) - 1) := by
    rw [show (-1 : F) - 1 = -2 by ring]
    exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr h2)
  exact (isCoprime_X_sub_C_of_isUnit_sub h).pow.mul_dvd hp hm

/-- When the product degree is the bound, all possible multiples are scalar multiples. -/
theorem pair_scalar {P : F[X]} {u v : ℕ} (hp : pair F u v ∣ P)
    (hd : P.natDegree ≤ u + v) : ∃ a : F, P = C a * pair F u v := by
  have hq : (P /ₘ pair F u v).natDegree = 0 := by
    rw [natDegree_divByMonic _ (pair_monic u v), pair_degree]
    exact Nat.sub_eq_zero_of_le hd
  have he := P.modByMonic_add_div (pair F u v)
  rw [(modByMonic_eq_zero_iff_dvd (pair_monic u v)).mpr hp, zero_add,
    eq_C_of_natDegree_eq_zero hq, mul_comm] at he
  exact ⟨_, he.symm⟩

/-- The sum of the local rows is supported at most in the top position. -/
theorem sum_top {n : ℕ} {A B : F[X]} (ha : A.natDegree ≤ n) (hb : B.natDegree ≤ n)
    (hs : ∀ i < n, A.coeff i + B.coeff i = 0) :
    A + B = C (A.coeff n + B.coeff n) * X ^ n := by
  ext i
  rw [coeff_add, coeff_C_mul_X_pow]
  split
  · next e => rw [e]
  · next e =>
    by_cases h : i < n
    · exact hs i h
    rw [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < i),
      coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < i), add_zero]

/-- With no constant observation, the two top positions vanish separately.
The remaining divisibility conditions then force both rows to vanish. -/
theorem no_constant {n u v : ℕ} {A B : F[X]} (h2 : (2 : F) ≠ 0)
    (hn : 2 ≤ n) (huv : u + v = n - 1)
    (ha : A.natDegree ≤ n) (hb : B.natDegree ≤ n)
    (hu : (X - C (-1)) ^ u ∣ A) (hv : (X - C 1) ^ v ∣ B)
    (hs : ∀ i < n, A.coeff i + B.coeff i = 0)
    (ht : A.coeff n = 0) (ht' : B.coeff n = 0) (hl : A.coeff (n - 1) = 0) :
    A = 0 ∧ B = 0 := by
  have he := sum_top ha hb hs
  rw [ht, ht', add_zero, map_zero, zero_mul] at he
  have hab : A = -B := eq_neg_of_add_eq_zero_left he
  have hpair := pair_dvd h2 hu (show (X - C 1) ^ v ∣ A by rw [hab]; exact dvd_neg.mpr hv)
  have ha0 : A = 0 := by
    by_contra hne
    have hle := natDegree_le_of_dvd hpair hne
    rw [pair_degree, huv] at hle
    apply leadingCoeff_ne_zero.mpr hne
    rw [← coeff_natDegree]
    rcases show A.natDegree = n ∨ A.natDegree = n - 1 by omega with h|h
    · rwa [h]
    · rwa [h]
  exact ⟨ha0, by rwa [ha0, zero_add] at he⟩

/-- For an even order with a constant row, the divisors differ in degree by one.
The coefficient just below the top excludes a nonzero scalar multiple. -/
theorem even_constant {m : ℕ} {A B : F[X]} (h2 : (2 : F) ≠ 0)
    (ha : A.natDegree ≤ 2 * m + 1) (hb : B.natDegree ≤ 2 * m + 1)
    (hu : (X - C (-1)) ^ m ∣ A) (hv : (X - C 1) ^ (m + 1) ∣ B)
    (hs : ∀ i < 2 * m + 1, A.coeff i + B.coeff i = 0)
    (ht : A.coeff (2 * m + 1) = -B.coeff (2 * m + 1))
    (hl : A.coeff (2 * m) = 0) : A = 0 ∧ B = 0 := by
  have he := sum_top ha hb hs
  rw [ht, neg_add_cancel, map_zero, zero_mul] at he
  have hab : A = -B := eq_neg_of_add_eq_zero_left he
  have hpair := pair_dvd h2 hu
    (show (X - C 1) ^ (m + 1) ∣ A by rw [hab]; exact dvd_neg.mpr hv)
  obtain ⟨a, heq⟩ := pair_scalar hpair (by omega)
  have hn : (pair F m (m+1)).coeff (2 * m) = -1 := by
    have hd : (pair F m (m+1)).natDegree = 2 * m + 1 := by rw [pair_degree]; omega
    have hnext := nextCoeff_of_natDegree_pos (p := pair F m (m+1)) (by omega)
    rw [hd, Nat.add_sub_cancel, pair_next, Nat.cast_succ] at hnext
    rw [← hnext]
    ring
  rw [heq, coeff_C_mul, hn, mul_neg, mul_one, neg_eq_zero] at hl
  have ha0 : A = 0 := by rw [heq, hl, map_zero, zero_mul]
  exact ⟨ha0, by rwa [ha0, zero_add] at he⟩

/-- The degree-n operator X∂−n annihilates the top monomial. -/
def trim (n : ℕ) (P : F[X]) : F[X] := X * derivative P - C (n : F) * P

/-- Coefficient action of X∂−n, including the constant position. -/
theorem trim_coeff (n : ℕ) (P : F[X]) (i : ℕ) :
    (trim n P).coeff i = ((i : F) - n) * P.coeff i := by
  rw [trim, coeff_sub, coeff_C_mul]
  cases i with
  | zero => rw [coeff_X_mul_zero, Nat.cast_zero]; ring
  | succ i => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]; ring

/-- At most one order of a prescribed factor is lost by X∂−n. -/
theorem trim_dvd {D P : F[X]} {m : ℕ} (h : D ^ m ∣ P) (n : ℕ) :
    D ^ (m - 1) ∣ trim n P :=
  dvd_sub (dvd_mul_of_dvd_right (pow_sub_one_dvd_derivative_of_pow_dvd h) _)
    (dvd_mul_of_dvd_right ((pow_dvd_pow D (Nat.sub_le _ _)).trans h) _)

/-- The missing next coefficient gives degree at most n−2 after trimming. -/
theorem trim_bound {n : ℕ} {A : F[X]} (ha : A.natDegree ≤ n)
    (hl : A.coeff (n - 1) = 0) : (trim n A).natDegree ≤ n - 2 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [trim_coeff]
  by_cases hv : n < i
  · rw [coeff_eq_zero_of_natDegree_lt (ha.trans_lt hv), mul_zero]
  rcases show i = n ∨ i = n - 1 by omega with e|e
  · rw [e, sub_self, zero_mul]
  · rw [e, hl, mul_zero]


end OddZeta.V3.Quotient.Minor

#lint+ docBlameThm
