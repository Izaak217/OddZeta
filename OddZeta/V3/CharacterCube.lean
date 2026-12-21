module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterDifference
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The relative cube period on the unit circle · v3.0.0

The cube is integrated over its interior with product Lebesgue measure.
For weights above one the integrals of the absolute values of the geometric
terms sum to the convergent zeta series. This gives the boundary formula
without any formal interchange of non-absolutely convergent sums.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube

open MeasureTheory HurwitzZeta Finset

/-- The open real unit cube. -/
def box (j : ℕ) : Set (Fin j → ℝ) := Set.univ.pi fun _ => Set.Ioo 0 1

/-- Its restricted Lebesgue measure. -/
def μ (j : ℕ) : Measure (Fin j → ℝ) := volume.restrict (box j)

/-- The cube measure is the product of the one-variable measures. -/
theorem prod_measure (j : ℕ) : μ j =
    Measure.pi (fun _ : Fin j => volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  Measure.restrict_pi_pi (fun _ : Fin j => (volume : Measure ℝ)) (fun _ => Set.Ioo 0 1)

/-- One-variable moment in the product integral. -/
theorem interval_moment (n : ℕ) :
    (∫ t in Set.Ioo (0 : ℝ) 1, t ^ n) = 1 / ((n : ℝ) + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]

/-- A moment of the product coordinate. -/
def monomial {j : ℕ} (n : ℕ) (x : Fin j → ℝ) : ℝ := ∏ i, x i ^ n

/-- The moments are integrable on the product. -/
theorem integrable_monomial (j n : ℕ) : Integrable (monomial n) (μ j) := by
  have h : IntegrableOn (fun t : ℝ => t ^ n) (Set.Ioo 0 1) volume :=
    ((continuous_id.pow n).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  rw [prod_measure]
  exact Integrable.fintype_prod (f := fun (_ : Fin j) (t : ℝ) => t ^ n) (fun _ => h)

/-- Product integration gives the shifted reciprocal power. -/
theorem moment (j n : ℕ) :
    (∫ x, monomial n x ∂μ j) = 1 / ((n : ℝ) + 1) ^ j := by
  rw [prod_measure]
  unfold monomial
  rw [integral_fintype_prod_eq_pow (fun t : ℝ => t ^ n), Fintype.card_fin,
    interval_moment, div_pow, one_pow]

/-- On the cube almost every factor belongs to the open interval. -/
theorem ae_box (j : ℕ) : ∀ᵐ x ∂μ j, ∀ i, 0 < x i ∧ x i < 1 := by
  have h : MeasurableSet (box j) := MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
  exact (ae_restrict_mem h).mono fun x hx i => hx i (Set.mem_univ i)

/-- The norm of each geometric term is just the corresponding monomial. -/
theorem norm_moment {z : ℂ} (hz : ‖z‖ = 1) (j n : ℕ) :
    (∫ x, ‖z ^ (n + 1) * (monomial n x : ℂ)‖ ∂μ j) = 1 / ((n : ℝ) + 1) ^ j := by
  rw [← moment]
  apply integral_congr_ae
  filter_upwards [ae_box j] with x hx
  have hn : 0 ≤ monomial n x := prod_nonneg fun i _ => pow_nonneg (hx i).1.le _
  rw [norm_mul, norm_pow, hz, one_pow, one_mul, Complex.norm_of_nonneg hn]

/-- The product lies strictly inside the disk on the interior. -/
theorem interior {j : ℕ} (hj : 0 < j) {x : Fin j → ℝ}
    (hx : ∀ i, 0 < x i ∧ x i < 1) : ‖((∏ i, x i : ℝ) : ℂ)‖ < 1 := by
  rw [Complex.norm_of_nonneg (prod_nonneg fun i _ => (hx i).1.le)]
  have h := prod_lt_prod_of_nonempty₀ (s := univ) (f := x) (g := fun _ => (1 : ℝ))
    (fun i _ => (hx i).1) (fun i _ => (hx i).2) ⟨⟨0, hj⟩, mem_univ _⟩
  simpa only [prod_const_one] using h

/-- The exact rational form paired with the real cube. -/
def period (j : ℕ) (z : ℂ) : ℂ :=
  ∫ x, z / (1 - z * ((∏ i, x i : ℝ) : ℂ)) ∂μ j

/-- Absolute integrability of the series over the cube allows termwise
integration for all arguments on the circle at order above one. -/
theorem period_series {j : ℕ} (hj : 1 < j) {z : ℂ} (hz : ‖z‖ = 1) :
    HasSum (fun n : ℕ => z ^ (n + 1) * ((1 / ((n : ℝ) + 1) ^ j : ℝ) : ℂ))
      (period j z) := by
  let F := fun (n : ℕ) (x : Fin j → ℝ) => z ^ (n + 1) * (monomial n x : ℂ)
  have hI (n : ℕ) : Integrable (F n) (μ j) :=
    (integrable_monomial j n).ofReal.const_mul _
  have hS : Summable fun n => ∫ x, ‖F n x‖ ∂μ j := by
    simp only [F, norm_moment hz]
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hj)
  have h := hasSum_integral_of_summable_integral_norm hI hS
  have he : (∫ x, ∑' n, F n x ∂μ j) = period j z := by
    apply integral_congr_ae
    filter_upwards [ae_box j] with x hx
    have hn : ‖z * ((∏ i, x i : ℝ) : ℂ)‖ < 1 := by
      rw [norm_mul, hz, one_mul]
      exact interior (Nat.zero_lt_of_lt hj) hx
    rw [div_eq_mul_inv]
    apply HasSum.tsum_eq
    apply ((hasSum_geometric_of_norm_lt_one hn).mul_left z).congr_fun
    intro n
    dsimp only [F]
    rw [mul_pow, ← Complex.ofReal_pow, monomial, ← prod_pow, pow_succ]
    ring
  rw [he] at h
  apply h.congr_fun
  intro n
  dsimp only [F]
  rw [integral_const_mul, integral_complex_ofReal, moment]

/-- Equality of the numerical cube period with the circular Dirichlet
value, including the unit-circle boundary. -/
theorem period_eq {f : ℕ} [NeZero f] (a : ZMod f) {j : ℕ} (hj : 1 < j) :
    period j (ZMod.stdAddChar a) = expZeta (ZMod.toAddCircle a) j := by
  have hj' : (1 : ℝ) < j := by exact_mod_cast hj
  have h := circle_series a hj'
  rw [Complex.ofReal_natCast] at h
  apply (period_series hj (show ‖ZMod.stdAddChar a‖ = 1 from Circle.norm_coe _)).unique
  apply h.congr_fun
  intro n
  rw [term, Real.rpow_neg (by positivity : (0 : ℝ) ≤ n + 1), Real.rpow_natCast, one_div]

end OddZeta.V3.Character.Cube

#lint+ docBlameThm

