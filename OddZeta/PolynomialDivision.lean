module

import Batteries.Tactic.Lint
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
public import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! # OddZeta.PolynomialDivision · v0.2.0 -/

@[expose] public section

/-! ## Fixed quotient and exact remainder (§2.1) -/

namespace OddZeta
open Polynomial Finset
variable {R : Type*} [CommRing R]

/-- The original kernel in reversed order. Entries beyond k + 1 are ignored. -/
noncomputable def kernel (b : ℕ → R) (k : ℕ) : R[X] :=
  ∑ i ∈ range (k + 2), C (b i) * X ^ (k + 1 - i)

/-- The weight of the j-th summand. -/
def weight (b : ℕ → R) (k j : ℕ) : R :=
  ∑ i ∈ range (k + 2), if i ≤ j then b i else 0

/-- Coefficient at the origin, retaining the exact constant remainder. -/
theorem quotient_remainder (P : R[X]) (k : ℕ) :
    (P /ₘ (X - C 1)).coeff k = P.eval 1 - ∑ i ∈ range (k + 1), P.coeff i := by
  induction k with
  | zero =>
    have h := congrArg (fun f : R[X] => f.coeff 0) (P.modByMonic_add_div (X - C 1))
    rw [modByMonic_X_sub_C_eq_C_eval] at h
    rw [sum_range_one]
    change (C (P.eval 1) + (X - C 1) * (P /ₘ (X - C 1))).coeff 0 = P.coeff 0 at h
    simp only [coeff_add, coeff_C_zero, mul_coeff_zero, coeff_sub, coeff_X_zero,
      zero_sub, neg_one_mul] at h
    rw [← h]
    ring
  | succ k ih =>
    have h := coeff_divByMonic_X_sub_C_rec P 1 k
    rw [one_mul, ih] at h
    rw [sum_range_succ _ (k + 1)]
    rw [← sub_sub, h]
    ring

/-- A monomial contributes exactly above the coefficient threshold. -/
theorem monomial_quotient (a : R) (d k : ℕ) :
    ((C a * X ^ d) /ₘ (X - C 1)).coeff k = if k < d then a else 0 := by
  rw [quotient_remainder]
  simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, coeff_C_mul_X_pow,
    sum_ite_eq', mem_range]
  split_ifs <;> first | omega | ring

/-- Taking the quotient coefficient commutes with finite sums. -/
theorem quotient_sum {ι : Type*} (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    ((∑ i ∈ s, f i) /ₘ (X - C 1)).coeff k =
      ∑ i ∈ s, (f i /ₘ (X - C 1)).coeff k := by
  simp only [quotient_remainder, eval_finsetSum, finsetSum_coeff, sum_sub_distrib]
  rw [sum_comm (s := range (k + 1))]

/-- A single monomial of the input series, with arbitrary scalar. -/
theorem fixed_quotient (b : ℕ → R) (k j : ℕ) (a : R) :
    ((kernel b k * (C a * X ^ j)) /ₘ (X - C 1)).coeff k = weight b k j * a := by
  rw [kernel, sum_mul, quotient_sum, weight, sum_mul]
  refine sum_congr rfl ?_
  intro i hi
  rw [mem_range] at hi
  rw [mul_mul_mul_comm, ← map_mul, ← pow_add, monomial_quotient]
  have h : k < k + 1 - i + j ↔ i ≤ j := by omega
  simp only [h, ite_mul, zero_mul]

/-- Both expressions for a finite weighted sum, with no discarded remainder. -/
theorem finite_division (b a : ℕ → R) (k M : ℕ) :
    let P := kernel b k * ∑ j ∈ range (M + 1), C (a j) * X ^ j
    (∑ j ∈ range (M + 1), weight b k j * a j) =
      P.eval 1 - ∑ i ∈ range (k + 1), P.coeff i := by
  dsimp only
  rw [← quotient_remainder, mul_sum, quotient_sum]
  simp only [fixed_quotient]

end OddZeta

/-! ## Passing to the infinite series in §2.1 -/

namespace OddZeta
open Finset

/-- Split the first i terms off an arbitrary absolutely summable sequence. -/
theorem weighted_tail (f : ℕ → ℝ) {s : ℝ} (h : HasSum f s) (i : ℕ) (b : ℝ) :
    HasSum (fun j => (if i ≤ j then b else 0) * f j)
      (b * (s - ∑ j ∈ range i, f j)) := by
  let u := fun j => if j < i then f j else (0 : ℝ)
  have hu : HasSum u (∑ j ∈ range i, u j) :=
    hasSum_sum_of_ne_finset_zero (by intro j hj; simp [u, mem_range.mpr.mt hj])
  have he : (∑ j ∈ range i, u j) = ∑ j ∈ range i, f j := by
    apply sum_congr rfl
    intro j hj
    simp [u, mem_range.mp hj]
  rw [he] at hu
  convert (h.sub hu).mul_left b using 1
  funext j
  by_cases hij : i ≤ j
  · simp [u, hij, Nat.not_lt.mpr hij]
  · simp [u, hij, Nat.lt_of_not_ge hij]

/-- Sum the tails of a convergent real series against the kernel coefficients. -/
theorem weighted_series (f b : ℕ → ℝ) (k : ℕ) {s : ℝ} (h : HasSum f s) :
    HasSum (fun j => weight b k j * f j)
      ((∑ i ∈ range (k + 2), b i) * s -
        ∑ i ∈ range (k + 2), b i * ∑ j ∈ range i, f j) := by
  have ht := hasSum_sum (s := range (k + 2)) (fun i _ => weighted_tail f h i (b i))
  simpa only [mul_sub, sum_sub_distrib, ← sum_mul, weight] using ht

/-- The quotient itself gives the series, with harmonic correction at
each index, including the empty harmonic sum. -/
theorem quotient_zeta_series (s : ℕ) (hs : 1 < s) (b : ℕ → ℝ) (k : ℕ) :
    let f := fun j : ℕ => 1 / ((j : ℝ) + 1) ^ s
    HasSum (fun j : ℕ => ((kernel b k * (Polynomial.C (f j) * Polynomial.X ^ j)) /ₘ
        (Polynomial.X - Polynomial.C 1)).coeff k)
      ((∑ i ∈ range (k + 2), b i) * (∑' j : ℕ, f j) -
        ∑ i ∈ range (k + 2), b i * ∑ j ∈ range i, f j) := by
  intro f
  have hf : Summable f := by
    have hm := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hs)
    simpa only [Nat.cast_add, Nat.cast_one] using hm
  simp only [fixed_quotient]
  exact weighted_series f b k hf.hasSum

end OddZeta

/-! ## Arithmetic checks for §4 -/

namespace OddZeta

/-- Polynomial after applying the product rule to t^4 times the
reciprocal factor and inserting its five tabulated derivative values. -/
noncomputable def rhoPolynomial (t : ℝ) : ℝ :=
  let a : ℝ := 16 / 15
  let b : ℝ := -16 / 225
  let c : ℝ := 272 / 3375
  let d : ℝ := -1712 / 16875
  let e : ℝ := 37808 / 253125
  let g1 := 4 * t ^ 3 * a + t ^ 4 * b
  let g2 := 12 * t ^ 2 * a + 8 * t ^ 3 * b + t ^ 4 * c
  let g3 := 24 * t * a + 36 * t ^ 2 * b + 12 * t ^ 3 * c + t ^ 4 * d
  let g4 := 24 * a + 96 * t * b + 72 * t ^ 2 * c + 16 * t ^ 3 * d + t ^ 4 * e
  (3 * g1 + 45 * g2 + 34 * g3 + 6 * g4) / 5760

/-- Rational certificate for the resulting polynomial at the real logarithm.
It does not assume a numerical value of the logarithm or the expansion. -/
theorem rho_bounds :
    1.172 < rhoPolynomial (4 * Real.log 2) ∧ rhoPolynomial (4 * Real.log 2) < 1.173 := by
  have hl : 2.77258872 ≤ 4 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hu : 4 * Real.log 2 ≤ 2.77258873 := by linarith [Real.log_two_lt_d9]
  have h0 : 0 ≤ 4 * Real.log 2 := by linarith
  have a (i : ℕ) := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.77258872) hl i
  have b (i : ℕ) := pow_le_pow_left₀ h0 hu i
  unfold rhoPolynomial
  constructor <;> linarith only [hl, hu, a 2, a 3, a 4, b 2, b 3, b 4]

/-- Both grid endpoints in one formula, allowing either parity. -/
theorem signed_bracket (x R Q n m f σ : ℝ) (hq : 0 < Q) (hn : 0 < n)
    (hs : σ ^ 2 = 1) (hf : 0 ≤ f) (hp : f ≤ 1 - 2 / n)
    (hlo : f + 1 / n < σ * Q * (x - R) - m)
    (hhi : σ * Q * (x - R) - m < f + 2 / n) :
    0 < σ * (x - (R + σ * m / Q)) ∧
      σ * (x - (R + σ * (m + 1) / Q)) < 0 := by
  have h (a : ℝ) : σ * (x - (R + σ * a / Q)) =
      (σ * Q * (x - R) - a) / Q := by
    field_simp
    linear_combination -a * hs
  rw [h, h]
  exact ⟨div_pos (by linarith [one_div_pos.mpr hn]) hq,
    div_neg_of_neg_of_pos (by linarith) hq⟩

/-- The mesh estimate 4/q with n < 3q yields the numerical factor 14. -/
theorem gain_constant (u m f n q : ℝ) (hn : 0 < n) (hq : 0 < q)
    (hs : n < 3 * q) (hf : 0 ≤ f) (ht : f < 4 / q)
    (hlo : f + 1 / n < u - m) (hhi : u - m < f + 2 / n) :
    1 / n < u - m ∧ u - m < 14 / n := by
  have h : 4 / q < 12 / n := (div_lt_div_iff₀ hq hn).mpr (by linarith)
  have e : (14 : ℝ) / n = 12 / n + 2 / n := by ring
  constructor <;> linarith

end OddZeta

/-! ## Origin coefficients of the two rational fractions (§2)

All inverse series here have a unit constant term. The remainder is
kept in its own series before taking the coefficient of degree k.
-/

namespace OddZeta.Kernel.Den
open Finset PowerSeries
variable {K : Type*} [Field K]

/-- Evaluation of the reversed polynomial at a nonzero argument. -/
theorem kernel_reversed {P : Polynomial K} {k : ℕ} (hk : P.natDegree ≤ k+1)
    {x : K} (hx : x ≠ 0) :
    (kernel P.coeff k).eval x = x^(k+1) * P.eval x⁻¹ := by
  rw [kernel, Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range' (by
    omega : P.natDegree < k+2), mul_sum]
  apply sum_congr rfl
  intro i hi
  have he : i ≤ k+1 := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    pow_sub₀ _ hx he, inv_pow]
  ring

/-- The geometric series, with coefficients starting at degree zero. -/
theorem origin_geometric :
    ((1:K⟦X⟧)-X)⁻¹ = mk (fun _ => (1:K)) := by
  have hm : ((1:K⟦X⟧)-X)*mk (fun _ => (1:K)) = 1 := by
    ext n
    rw [sub_mul, one_mul, map_sub, coeff_one]
    cases n with
    | zero => simp [coeff_zero_X_mul]
    | succ n => simp [coeff_succ_X_mul]
  calc
    _ = ((1:K⟦X⟧)-X)⁻¹ * (((1:K⟦X⟧)-X)*mk (fun _ => (1:K))) := by rw [hm, mul_one]
    _ = _ := by rw [← mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), one_mul]

/-- The reversed denominator contributes a minus sign at every degree. -/
theorem origin_negative :
    ((X:K⟦X⟧)-1)⁻¹ = -((1:K⟦X⟧)-X)⁻¹ := by
  have hm : ((X:K⟦X⟧)-1)*(-((1:K⟦X⟧)-X)⁻¹) = 1 := by
    rw [mul_neg, ← neg_mul, neg_sub, PowerSeries.mul_inv_cancel _ (by simp)]
  calc
    _ = ((X:K⟦X⟧)-1)⁻¹ * (((X:K⟦X⟧)-1)*(-((1:K⟦X⟧)-X)⁻¹)) := by rw [hm, mul_one]
    _ = _ := by rw [← mul_assoc, PowerSeries.inv_mul_cancel _ (by simp), one_mul]

/-- Multiplication by the geometric series gives all prefix sums. -/
theorem origin_prefix (P : Polynomial K) (j : ℕ) :
    coeff j ((P:K⟦X⟧) * (1-X)⁻¹) = ∑ i ∈ range (j+1), P.coeff i := by
  rw [origin_geometric, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Polynomial.coeff_coe, coeff_mk, mul_one]

/-- Prefix sums with the same padding convention as the original quotient. -/
theorem origin_weight {P : Polynomial K} {k : ℕ} (hk : P.natDegree ≤ k+1) (j : ℕ) :
    weight P.coeff k j = ∑ i ∈ range (j+1), P.coeff i := by
  unfold weight
  rcases le_total (j+1) (k+2) with h|h
  · rw [← sum_subset (range_mono h) (f := fun i => if i ≤ j then P.coeff i else 0)
      (by intro i _ hi; rw [mem_range] at hi; exact ite_eq_right (by omega))]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    exact ite_eq_left (by omega)
  · rw [← sum_subset (range_mono h) (f := P.coeff) (by
      intro i _ hi
      rw [mem_range] at hi
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega))]
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    exact ite_eq_left (by omega)

/-- Formal generating function of the weights for any polynomial. -/
theorem origin_generating {P : Polynomial K} {k : ℕ} (hk : P.natDegree ≤ k+1) :
    mk (weight P.coeff k) = (P:K⟦X⟧) * (1-X)⁻¹ := by
  ext j
  rw [coeff_mk, origin_prefix, origin_weight hk]

/-- The negative of the remainder coefficient contributes positive D. -/
theorem origin_remainder (D : K) (k : ℕ) :
    -coeff k (C D * (X-1)⁻¹) = D := by
  rw [origin_negative, origin_geometric, coeff_C_mul, map_neg, coeff_mk]
  ring

/-- The exact two-coefficient identity, preserving the remainder term. -/
theorem origin_finite (b a : ℕ → K) (k M : ℕ) :
    let P := kernel b k * ∑ j ∈ range (M + 1), Polynomial.C (a j) * Polynomial.X ^ j
    let D := P.eval 1
    (∑ j ∈ range (M + 1), weight b k j * a j) =
      coeff k ((P:K⟦X⟧) * (X-1)⁻¹) - coeff k (C D * (X-1)⁻¹) := by
  dsimp only
  rw [finite_division, origin_negative, mul_neg, map_neg, origin_prefix, coeff_C_mul,
    map_neg, origin_geometric, coeff_mk]
  ring

end OddZeta.Kernel.Den

#lint+ docBlameThm
