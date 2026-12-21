module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientMinor
public import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientMinorOdd · v3.0.0

Uniform quotients §4.3, odd s with the constant observation.
Trimming the two polynomials forces reflection symmetry even in
positive characteristic larger than the polynomial degrees.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Minor

open Polynomial

variable {F : Type*} [Field F]

/-- Coefficients of reflection in the origin. -/
theorem coeff_flip (P : F[X]) (i : ℕ) : (P.comp (-X)).coeff i = (-1 : F) ^ i * P.coeff i := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [add_comp, coeff_add, hp, hq, coeff_add, mul_add]
  | monomial n a =>
    have h : (-1 : F[X]) ^ n = C ((-1 : F) ^ n) := by simp
    rw [monomial_comp, neg_pow, h, ← mul_assoc, ← map_mul, coeff_C_mul_X_pow,
      ← C_mul_X_pow_eq_monomial, coeff_C_mul_X_pow]
    split
    · next e => rw [e, mul_comm]
    · rw [mul_zero]

/-- Trimming an almost cancelling pair gives exact negatives. -/
theorem trim_opposite {n : ℕ} {A B : F[X]} (ha : A.natDegree ≤ n) (hb : B.natDegree ≤ n)
    (hs : ∀ i < n, A.coeff i + B.coeff i = 0) : trim n A = -trim n B := by
  apply eq_neg_of_add_eq_zero_left
  ext i
  rw [coeff_add, trim_coeff, trim_coeff, ← mul_add, coeff_zero]
  rcases lt_trichotomy i n with h|h|h
  · rw [hs i h, mul_zero]
  · rw [h, sub_self, zero_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (ha.trans_lt h),
      coeff_eq_zero_of_natDegree_lt (hb.trans_lt h), add_zero, mul_zero]

/-- Reflection fixes a paired product of equal exponents. -/
theorem pair_reflect (u : ℕ) : (pair F u u).comp (-X) = pair F u u := by
  have he : (X - C (-1)) * (X - C 1) = (X ^ 2 - 1 : F[X]) := by
    rw [map_neg, map_one]
    ring
  rw [pair, ← mul_pow, he, pow_comp, sub_comp, pow_comp, X_comp, one_comp, neg_sq]

/-- Trimming preserves reflection symmetry in both directions for an even top degree. -/
theorem reflect_of_trim {m : ℕ} {A : F[X]} (ha : A.natDegree ≤ 2 * m)
    (hc : ∀ i < 2 * m, (i : F) ≠ ((2 * m : ℕ) : F))
    (ht : (trim (2 * m) A).comp (-X) = trim (2 * m) A) : A.comp (-X) = A := by
  ext i
  rw [coeff_flip]
  rcases lt_trichotomy i (2 * m) with hi|hi|hi
  · have h := congrArg (fun P : F[X] => P.coeff i) ht
    rw [coeff_flip, trim_coeff, mul_left_comm] at h
    exact mul_left_cancel₀ (sub_ne_zero.mpr (hc i hi)) h
  · rw [hi, pow_mul, neg_one_sq, one_pow, one_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (ha.trans_lt hi), mul_zero]

/-- Distinct coefficients below the characteristic stay distinct after casting. -/
theorem cast_ne_below {ℓ i n : ℕ} [CharP F ℓ] (hn : n < ℓ) (hi : i < n) :
    (i : F) ≠ (n : F) := by
  intro he
  have h : ((n - i : ℕ) : F) = 0 := by rw [Nat.cast_sub hi.le, he, sub_self]
  have hl := Nat.le_of_dvd (by omega : 0 < n - i) ((CharP.cast_eq_zero_iff F ℓ _).mp h)
  omega

/-- Odd order with a constant row, over any residue field of sufficiently large characteristic. -/
theorem odd_constant {m ℓ : ℕ} [CharP F ℓ] {A B : F[X]} (hm : 1 ≤ m) (hℓ : 2 * m < ℓ)
    (ha : A.natDegree ≤ 2 * m) (hb : B.natDegree ≤ 2 * m)
    (hu : (X - C (-1)) ^ m ∣ A) (hv : (X - C 1) ^ m ∣ B)
    (hs : ∀ i < 2 * m, A.coeff i + B.coeff i = 0)
    (ht : A.coeff (2 * m) = B.coeff (2 * m))
    (hl : A.coeff (2 * m - 1) = 0) : A = 0 ∧ B = 0 := by
  have h2 : (2 : F) ≠ 0 := by
    simpa using (cast_ne_below (F := F) (n := 2) (ℓ := ℓ) (by omega) (i := 0) (by omega)).symm
  have hk := trim_opposite ha hb hs
  have hv' : (X - C 1) ^ (m - 1) ∣ trim (2 * m) A :=
    hk.symm ▸ (dvd_neg.mpr (trim_dvd hv (2 * m)))
  have hd := pair_dvd h2 (trim_dvd hu (2 * m)) hv'
  obtain ⟨a, he⟩ := pair_scalar hd ((trim_bound ha hl).trans (by omega))
  have href : A.comp (-X) = A := by
    apply reflect_of_trim ha (fun _ hi => cast_ne_below hℓ hi)
    rw [he, mul_comp, C_comp, pair_reflect]
  have h₁ : A.eval 1 = 0 := by
    have h₀ : A.eval (-1) = 0 := dvd_iff_isRoot.mp ((dvd_pow_self _ (by omega : m ≠ 0)).trans hu)
    simpa [eval_comp, h₀] using congrArg (Polynomial.eval 1) href.symm
  have h₂ : B.eval 1 = 0 := dvd_iff_isRoot.mp ((dvd_pow_self _ (by omega : m ≠ 0)).trans hv)
  have htop := sum_top ha hb hs
  have hval := congrArg (Polynomial.eval 1) htop
  have hsum : A.coeff (2 * m) + B.coeff (2 * m) = 0 := by
    simpa [h₁, h₂] using hval.symm
  rw [hsum, map_zero, zero_mul] at htop
  rw [← ht, ← two_mul] at hsum
  have hz := (mul_eq_zero.mp hsum).resolve_left h2
  have hab := eq_neg_of_add_eq_zero_left htop
  have hpair := pair_dvd h2 hu (show (X - C 1) ^ m ∣ A by rw [hab]; exact dvd_neg.mpr hv)
  have ha0 : A = 0 := by
    by_contra hne
    have hle := natDegree_le_of_dvd hpair hne
    rw [pair_degree] at hle
    apply leadingCoeff_ne_zero.mpr hne
    rwa [← coeff_natDegree, show A.natDegree = 2 * m by omega]
  exact ⟨ha0, by rwa [ha0, zero_add] at htop⟩

end OddZeta.V3.Quotient.Minor

#lint+ docBlameThm
