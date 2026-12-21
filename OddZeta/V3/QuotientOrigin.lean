module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientWeak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientOrigin · v3.0.0

Uniform quotients §5.1. If N/h were unbounded, normalize by (h/N)^(s−1).
Every lower jet goes to zero. The filtered inverse transfers this to the
last layer where the two opposite prescribed profiles give a contradiction.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction

open Polynomial Finset

open Filter Topology

variable {N h : ℕ → ℕ} {s m : ℕ} {a b : ℂ} {χ : Bool → ℂ}

/-- Natural denominators tending to infinity have complex reciprocals
converging to zero. -/
theorem inv_limit (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => (N n : ℂ)⁻¹) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => (N n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto _).comp ht

/-- The leading coefficient in N of the shifted jet is (−1)^j P(a). -/
theorem shifted_limit (hN : Tendsto N atTop atTop) (a : ℂ) (j : ℕ) (P : ℂ[X]) :
    Tendsto (fun n => (N n : ℂ)⁻¹ ^ j * shiftedJet a (N n) j P) atTop
      (𝓝 ((-1 : ℂ) ^ j * P.eval a)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    simpa only [map_add, eval_add, mul_add] using hp.add hq
  | monomial k c =>
    have ht : Tendsto (fun n => (k : ℂ) * (N n : ℂ)⁻¹ - 1) atTop (𝓝 (-1)) := by
      simpa using ((inv_limit hN).const_mul (k : ℂ)).sub_const 1
    apply ((ht.pow j).mul_const (eval a (monomial k c))).congr'
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with n hn
    have hne : (N n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [show (k : ℂ) * (N n : ℂ)⁻¹ - 1 = (N n : ℂ)⁻¹ * (k - (N n : ℂ)) by
      rw [mul_sub, inv_mul_cancel₀ hne, mul_comm], mul_pow, ← C_mul_X_pow_eq_monomial, C_mul',
      map_smul, shiftedJet, LinearMap.comp_apply, shifted_monomial, map_smul,
      eval_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    change _ = _ * (c * (_ * (X ^ k : ℂ[X]).eval a))
    ring

/-- Algebraic scaling identity, valid even before the limit is taken. -/
theorem normalized_jet {N h j m : ℕ} (hj : j ≤ m)
    (hχ : a ^ N ≠ 0) (W : ℂ[X]) :
    jet (a ^ h) j (((h : ℂ) / N) ^ m • W) =
      (a ^ N)⁻¹ * ((h : ℂ) / N) ^ (m - j) *
        ((N : ℂ)⁻¹ ^ j * shiftedJet a N j (X ^ N * W.comp (X ^ h))) := by
  rw [map_smul, smul_eq_mul, shiftedJet_comp,
    show ((h : ℂ) / N) ^ m =
      ((h : ℂ) / N) ^ (m-j) * ((h : ℂ) / N) ^ j by rw [← pow_add, Nat.sub_add_cancel hj],
    div_eq_mul_inv, mul_pow _ _ j]
  calc
    _ = (a ^ N)⁻¹ * a ^ N * (((h : ℂ) * (N : ℂ)⁻¹) ^ (m-j) *
        ((h : ℂ) ^ j * (N : ℂ)⁻¹ ^ j) * jet (a ^ h) j W) := by rw [inv_mul_cancel₀ hχ, one_mul]
    _ = _ := by ring

/-- All lower scaled jets converge to zero if h/N tends to zero. -/
theorem lower_limit (ha : a ^ 2 = -1) (hN : Tendsto N atTop atTop)
    (hy : Tendsto (fun n => (h n : ℂ) / N n) atTop (𝓝 0))
    (hχ : ∀ n t, point a t ^ N n = χ t) (hstep : ∀ n t, point a t ^ h n = point b t)
    {W : ℕ → ℂ[X]} {A : ℂ[X]}
    (he : ∀ n, circle ℂ m ∣ X ^ N n * (W n).comp (X ^ h n) - A) :
    Tendsto (fun n => jets b m (((h n : ℂ) / N n) ^ m • W n)) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  rintro ⟨t, j⟩
  have hlt := (hy.pow (m - j.val)).const_mul (χ t)⁻¹
  have ht := hlt.mul (shifted_limit hN (point a t) j.val A)
  rw [zero_pow (by omega : m - j.val ≠ 0), mul_zero, zero_mul] at ht
  apply ht.congr'
  filter_upwards with n
  change _ = jet (point b t) j.val _
  rw [← hstep n t, normalized_jet j.isLt.le (pow_ne_zero _ (point_ne ha t)),
    shiftedJet_congr (point_sq ha t) (he n) j.isLt, hχ n t]

end OddZeta.V3.Quotient.Obstruction

#lint+ docBlameThm
