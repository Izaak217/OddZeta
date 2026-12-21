module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterDlog
public import OddZeta.V3.CharacterCube
public import OddZeta.V3.CharacterProjection
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # The cube, the normal circle and the ordered torus periods · v3.0.0

Here the torus marking is evaluated as an ordered product of actual
circle integrals and the cube marking as a Lebesgue integral. The
compatibility of these analytic pairings with cohomological comparison
is a separate geometric input.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube.Pair

open Finset MeasureTheory

variable {d n : ℕ} {z : ℂ}

/-- The full closed real cube misses the divisor at a nonsingular phase. -/
theorem closed_cube (hz : ‖z‖ = 1) (hne : z ≠ 1) (t : Fin n → ℝ)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) : normal z (fun i => (t i : ℂ)) ≠ 0 := by
  intro h
  rw [normal, ← Complex.ofReal_prod, sub_eq_zero] at h
  have he := congrArg norm h
  rw [norm_one, norm_mul, hz, one_mul,
    Complex.norm_of_nonneg (prod_nonneg fun i _ => (ht i).1)] at he
  rw [← he, Complex.ofReal_one, mul_one] at h
  exact hne h.symm

/-- The ordered real cube and its ambient volume form pair to one. -/
theorem volume (n : ℕ) : (∫ _ : Fin n → ℝ, (1 : ℂ) ∂μ n) = 1 := by
  have h := congrArg Complex.ofReal (moment n 0)
  simpa only [monomial, pow_zero, prod_const_one, Nat.cast_zero, zero_add, one_pow, div_one,
    Complex.ofReal_one, ← integral_complex_ofReal] using h

/-- Evaluation in terms of the algebraic reciprocal-normal differential,
including the order of the coordinates. -/
theorem cube_pairing (d : ℕ) (z : ℂ) :
    (∫ x, (ordered (fun i => (x i : ℂ)) (-dlog z (fun i => (x i : ℂ)))).det ∂μ (d+1)) =
      period (d+1) z := by
  apply integral_congr_ae
  filter_upwards [ae_box (d+1)] with x hx
  have h : ∏ i, (x i : ℂ) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => Complex.ofReal_ne_zero.mpr (hx i).1.ne'
  rw [logarithmic_wedge _ _ h, integrand, normal, ← Complex.ofReal_prod]

/-- A unit circle in a torus coordinate never meets the zero section. -/
theorem torus_circle {x : ℂ} (hx : ‖x‖ = 1) : x ≠ 0 :=
  norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)

/-- The small normal circle misses both punctures. -/
theorem normal_circle {x : ℂ} {r : ℝ} (hr : 0 < r) (hr' : r < 1) (hx : ‖x‖ = r) :
    x ≠ 0 ∧ x ≠ 1 := by
  refine ⟨norm_ne_zero_iff.mp (hx.trans_ne hr.ne'), ?_⟩
  rintro rfl
  exact hr'.ne' (norm_one.symm.trans hx)

/-- The one-dimensional pullback of dlog under the power map. -/
theorem power_dlog {x : ℂ} (hx : x ≠ 0) (N : ℕ) :
    deriv (fun y => y ^ (N+1)) x / x ^ (N+1) = ((N+1 : ℕ) : ℂ) * x⁻¹ := by
  rw [deriv_pow_field, Nat.add_sub_cancel, pow_succ]
  field_simp

/-- The positively oriented period of a logarithmic one-form. -/
theorem circle {r : ℝ} (hr : 0 < r) : (∮ u in C(0, r), u⁻¹) = tau := by
  simpa only [sub_zero, tau] using circleIntegral.integral_sub_center_inv 0 hr.ne'

/-- Product of the normal circle and the ordered logarithmic torus.
The normal-first expression carries the sign found by the determinant. -/
def oriented (r : ℝ) (d : ℕ) : ℂ :=
  (-1 : ℂ) ^ (d+1) * (∮ u in C(0, r), u⁻¹) *
    ∏ _ : Fin d, (∮ u in C(0, 1), u⁻¹)

/-- With the normal-first residue correction the marked Tate period is
the same in every embedding. -/
theorem marked (d : ℕ) {r : ℝ} (hr : 0 < r) :
    (-1 : ℂ) ^ (d+1) * oriented r d = tau ^ (d+1) := by
  rw [oriented, circle hr, circle zero_lt_one, prod_const, card_univ, Fintype.card_fin,
    ← mul_assoc, ← mul_assoc, ← pow_two, ← pow_mul, mul_comm (d+1), pow_mul,
    neg_one_sq, one_pow, one_mul, pow_succ']

end OddZeta.V3.Character.Cube.Pair

#lint+ docBlameThm
