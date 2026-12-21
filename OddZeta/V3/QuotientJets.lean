module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientChannels
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # OddZeta.V3.QuotientJets · v3.0.0

Shift windows §6. We use zero-based residue t, so the shift is (t+1)/r.
The operator P ↦ (XP)' acts before grouping coefficients by their exponent
modulo r. On X^t f(X^r) it has the prescribed multiplier t+1+rY∂_Y.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient

open Polynomial Finset

variable {F : Type*} [Field F]

/-- The residue selector maps X^(rv+t) to c^v and all other residue classes to zero. -/
def selectResidue (r t : ℕ) (c : F) : F[X] →ₗ[F] F :=
  lsum fun n => LinearMap.mulLeft F (if n % r = t then c ^ (n / r) else 0)

/-- Exact value of the selector on a monomial. -/
theorem select_monomial (r t : ℕ) (c a : F) (n : ℕ) :
    selectResidue r t c (C a * X ^ n) = (if n % r = t then c ^ (n / r) else 0) * a := by
  rw [selectResidue, C_mul_X_pow_eq_monomial, lsum_apply, sum_monomial_index _ _ (by simp)]
  rfl

/-- Translation by a whole orbit scales the selected residue by c. -/
theorem select_translate {r : ℕ} (hr : 0 < r) (t : ℕ) (c : F) (P : F[X]) :
    selectResidue r t c (X ^ r * P) = c * selectResidue r t c P := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, mul_comm (X ^ r), ← pow_add,
      select_monomial, select_monomial, Nat.add_mod_right, Nat.add_div_right _ hr, pow_succ]
    split <;> ring

/-- The ordinary Euler operator for the positive index, including the initial one. -/
def euler (F : Type*) [Field F] : Module.End F F[X] :=
  derivative.comp (LinearMap.mulLeft F X)

/-- A power of the operator multiplies degree n by (n+1)^j. -/
theorem euler_power (n j : ℕ) :
    (euler F ^ j) (X ^ n) = ((n : F) + 1) ^ j • (X ^ n : F[X]) := by
  have he : euler F (X ^ n) = ((n : F) + 1) • (X ^ n : F[X]) := by
    change derivative (X * X ^ n) = _
    rw [← pow_succ', derivative_X_pow_succ, C_mul']
  induction j with
  | zero => rw [pow_zero, pow_zero, one_apply_eq_self, one_smul]
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, he, smul_smul, pow_succ]

/-- Each application of the Euler operator loses at most one order of vanishing. -/
theorem euler_dvd {D P : F[X]} {d : ℕ} (hd : D ^ d ∣ P) (j : ℕ) :
    D ^ (d - j) ∣ (euler F ^ j) P := by
  induction j with
  | zero => simpa using hd
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ← Nat.sub_sub]
    exact pow_sub_one_dvd_derivative_of_pow_dvd (dvd_mul_of_dvd_right ih X)

/-- Unscaled moment in a single residue class, defined over the coefficient field. -/
def moment (r t j : ℕ) (c : F) : F[X] →ₗ[F] F :=
  (selectResidue r t c).comp (euler F ^ j)

/-- An order-j moment depends only on the class modulo (X^r−c)^d for j < d. -/
theorem moment_congr {r j d : ℕ} {c : F} (hr : 0 < r) (hj : j < d)
    {P Q : F[X]} (hp : (X ^ r - C c) ^ d ∣ P - Q) (t : ℕ) :
    moment r t j c P = moment r t j c Q := by
  have hdiv := (dvd_pow_self (X ^ r - C c) (show d - j ≠ 0 by omega)).trans (euler_dvd hp j)
  obtain ⟨U, hu⟩ := hdiv
  rw [← sub_eq_zero, ← map_sub, moment, LinearMap.comp_apply, hu, sub_mul, map_sub,
    select_translate hr, C_mul', map_smul, smul_eq_mul, sub_self]

/-- Number of terms of the selected residue present at the specified truncation. -/
def countTerms (r t M : ℕ) : ℕ := if t ≤ M then (M - t) / r + 1 else 0

/-- The last retained index satisfies rv+t ≤ M, including the case of an empty block. -/
theorem lt_countTerms {r : ℕ} (hr : 0 < r) (t M v : ℕ) :
    v < countTerms r t M ↔ r * v + t ≤ M := by
  unfold countTerms
  split
  · rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hr, Nat.mul_comm v r]
    omega
  · omega

/-- Finite reindexing by the quotient and remainder of the original degree. -/
theorem sum_by_residue {r t : ℕ} (ht : t < r) (M : ℕ) (f : ℕ → F) :
    (∑ n ∈ range (M + 1) with n % r = t, f n) =
      ∑ v ∈ range (countTerms r t M), f (r * v + t) := by
  have hr : 0 < r := by omega
  symm
  apply sum_bij (fun v _ => r * v + t)
  · intro v hv
    rw [mem_filter, mem_range, Nat.lt_succ_iff, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    exact ⟨(lt_countTerms hr t M v).mp (mem_range.mp hv), rfl⟩
  · intro v _ w _ h
    exact Nat.eq_of_mul_eq_mul_left hr (Nat.add_right_cancel h)
  · intro n hn
    rw [mem_filter, mem_range, Nat.lt_succ_iff] at hn
    have he : r * (n / r) + t = n := by rw [← hn.2, Nat.div_add_mod]
    exact ⟨n / r, mem_range.mpr ((lt_countTerms hr _ _ _).mpr (he.trans_le hn.1)), he⟩
  · intro v _
    rfl

/-- Unscaled finite residue formula, also valid for the alternating circle blocks. -/
theorem moment_input [CharZero F] {r t j s : ℕ} (ht : t < r) (hj : j ≤ s) (c : F) (M : ℕ) :
    moment r t j c (input F s M) =
      ∑ v ∈ range (countTerms r t M), c ^ v / ((↑(r * v + t) : F) + 1) ^ (s - j) := by
  have hr : 0 < r := by omega
  calc
    _ = ∑ n ∈ range (M + 1) with n % r = t, c ^ (n / r) / ((n : F) + 1) ^ (s - j) := by
      rw [input, map_sum, sum_filter]
      apply sum_congr rfl
      intro n _
      have hx : selectResidue r t c (X ^ n) =
          if n % r = t then c ^ (n / r) else 0 := by
        simpa using select_monomial r t c 1 n
      rw [moment, LinearMap.comp_apply, C_mul', map_smul, euler_power, map_smul,
        map_smul, smul_eq_mul, smul_eq_mul, hx]
      have hn : (n : F) + 1 ≠ 0 := by
        rw [← Nat.cast_succ]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have he : ((n : F) + 1) ^ s = ((n : F) + 1) ^ (s - j) * ((n : F) + 1) ^ j := by
        rw [← pow_add, Nat.sub_add_cancel hj]
      rw [he]
      split
      · field_simp
      · simp
    _ = _ := by
      rw [sum_by_residue ht]
      simp only [Nat.mul_add_div hr, Nat.div_eq_of_lt ht, Nat.add_zero]

/-- Truncated Lerch value, using the same indexing and damping as the infinite series. -/
def partialPhi (c : F) (k r t M : ℕ) : F :=
  ∑ v ∈ range (countTerms r t M), c ^ v / ((v : F) + ((t : F) + 1) / r) ^ k

/-- The r^(s−j) factor and the shift (t+1)/r are both forced by the original powers. -/
theorem scaled_moment [CharZero F] {r t j s : ℕ} (ht : t < r) (hj : j ≤ s) (c : F) (M : ℕ) :
    (r : F) ^ (s - j) * moment r t j c (input F s M) = partialPhi c (s - j) r t M := by
  have hr : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [moment_input ht hj, mul_sum, partialPhi]
  apply sum_congr rfl
  intro v _
  have he : (↑(r * v + t) : F) + 1 = r * ((v : F) + ((t : F) + 1) / r) := by
    rw [Nat.cast_add, Nat.cast_mul, mul_add, mul_div_cancel₀ _ hr, add_assoc]
  rw [he, mul_pow]
  field_simp

/-- Extract the exact truncated shifted value directly from the joint input residue.
This applies to each grid factor separately without any splitting assumption. -/
theorem grid_moment [CharZero F] {ι : Type*} {S : Finset ι} {r d : ι → ℕ}
    {i : ι} {t j s : ℕ} (hi : i ∈ S) (ht : t < r i) (hj : j < d i) (hs : j ≤ s)
    (c : ι → F) (M : ℕ) :
    (r i : F) ^ (s - j) * moment (r i) t j (c i) (input F s M %ₘ grid S r d c) =
      partialPhi (c i) (s - j) (r i) t M := by
  have hd : (X ^ r i - C (c i)) ^ d i ∣ input F s M - input F s M %ₘ grid S r d c := by
    rw [modByMonic_eq_sub_mul_div, sub_sub_cancel]
    exact dvd_mul_of_dvd_left (dvd_prod_of_mem (fun k => (X ^ r k - C (c k)) ^ d k) hi) _
  rw [← moment_congr (by omega : 0 < r i) hj hd t, scaled_moment ht hs]

end OddZeta.V3.Quotient

#lint+ docBlameThm
