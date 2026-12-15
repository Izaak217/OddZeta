module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowMoments
public import OddZeta.SingleRowRates
/-! # OddZeta.SingleRowPhase · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Asym Asym.Ray Kernel Filter Asymptotics

/-- A constant of strictly positive decay order vanishes. -/
theorem vanish_const {a : ℝ} (h : Err 1 (fun _ => a)) : a = 0 :=
  tendsto_nhds_unique tendsto_const_nhds h.limit

/-- Uniqueness through the second inverse power. -/
theorem unique_quadratic {a b c : ℝ}
    (h : Err 3 (fun n => a+b*eps n+c*eps n^2)) : a=0 ∧ b=0 ∧ c=0 := by
  have hb := ((Err.basic 1).scale b)
  have hc := ((Err.basic 2).scale c)
  have h0 : a=0 := vanish_const ((((h.weaken (by decide : 1 ≤ 3)).minus hb).minus
    (hc.weaken (by decide : 1 ≤ 2))).eq (by intros; ring))
  subst a
  have h1 : Err 2 (fun n => b+c*eps n) := by
    refine h.mul_n.eq ?_
    intro n hn
    rw [eps]
    field_simp; ring
  have h2 : b=0 := vanish_const (((h1.weaken (by decide : 1 ≤ 2)).minus
    ((Err.basic 1).scale c)).eq (by intros; ring))
  subst b
  refine ⟨rfl,rfl,vanish_const (h1.mul_n.eq ?_)⟩
  intro n hn
  rw [eps]
  field_simp; ring

/-- Identify the known coefficients and retain only the unknown cubic term. -/
theorem Fourth.refine_known {f : ℕ → ℝ} (hf : Fourth f) {a b c : ℝ}
    (h : Err 3 (fun n => f n - (a+b*eps n+c*eps n^2))) :
    ∃ d : ℝ, Err 4 (fun n => f n - (a+b*eps n+c*eps n^2+d*eps n^3)) := by
  obtain ⟨x,y,z,d,hh⟩ := hf
  have he : Err 3 (fun n => (x-a)+(y-b)*eps n+(z-c)*eps n^2) :=
    ((h.minus (hh.weaken (by decide : 3 ≤ 4))).minus ((Err.basic 3).scale d)).eq
      (by intros; ring)
  obtain ⟨h1,h2,h3⟩ := unique_quadratic he
  rw [sub_eq_zero.mp h1,sub_eq_zero.mp h2,sub_eq_zero.mp h3] at hh
  exact ⟨d,hh⟩

/-- The scaled phase divided by its index has a fourth-order remainder
by two integrated Taylor expansions. -/
theorem ray_fourth {A k : ℕ} (hA : 0 < A) (hk : 0 < k) (e : ℕ) :
    Fourth (fun n => Witness.ray k A n e * eps n) := by
  have M := density_law hA
  have h1 := expect_fourth M (regular_test hA hk) e
  have h2 := expect_fourth M (regular_deriv hA hk) e
  have he : Fourth eps := ⟨0,1,0,0,(Err.zero 4).eq (by intros; ring)⟩
  refine (((h1.scale (middle A)).plus ((he.times h2).scale (-1))).scale
    ((k+2).factorial:ℝ)⁻¹).eq ?_
  intro n hn
  apply mul_left_cancel₀ (show ((k+2).factorial:ℝ) ≠ 0 by positivity)
  rw [mul_inv_cancel_left₀ (by positivity),ray_eq hA hn,← mul_assoc ((k+2).factorial:ℝ),Ray.tilted_mean hA hn hk,eps]
  field_simp; ring

/-- The actual first three coefficients for a fixed displacement. -/
theorem known_ray {A k : ℕ} (hA : 0 < A) (hk : 0 < k) (e : ℕ) :
    Err 2 (fun n => Witness.ray k A n e -
      (slope A k / multiplier A e * n + Ray.lambda A e k / multiplier A e +
        Ray.rho A e k / multiplier A e / n)) := by
  obtain ⟨K,b,h⟩ := expansion_log hA hk 1
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hm : 0 < multiplier A e := exp_pos _
  apply IsBigO.of_bound (K*(1+(e:ℝ))^b / multiplier A e)
  filter_upwards [h,hl.eventually (eventually_ge_atTop (e:ℝ)),
    eventually_gt_atTop (0:ℕ)] with n he hlog hn
  have hh := he e (by linarith)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (eps n)),eps]
  rw [show Witness.ray k A n e - (slope A k / multiplier A e * n +
      Ray.lambda A e k / multiplier A e + Ray.rho A e k / multiplier A e / n) =
      (multiplier A e * Witness.ray k A n e -
      (slope A k * n + Ray.lambda A e k + Ray.rho A e k / n)) / multiplier A e
      by field_simp,abs_div,abs_of_pos hm]
  exact (div_le_div_of_nonneg_right hh hm.le).trans_eq (by ring)

/-- The quadratic reciprocal phase used for the chord argument. -/
noncomputable def model (a b c d x : ℝ) : ℝ := a*x+b+c/x+d/x^2

/-- Every true corrected-grid phase has an inverse-square expansion with
a nonzero inverse-linear term and a controlled cubic-order remainder. -/
theorem phase_model {A k : ℕ} (hA : 0 < A) (hk : 0 < k) (e : ℕ) :
    ∃ a b c d : ℝ, c ≠ 0 ∧ Err 3
      (fun n => Witness.ray k A n e - model a b c d n) := by
  let a := slope A k / multiplier A e
  let b := Ray.lambda A e k / multiplier A e
  let c := Ray.rho A e k / multiplier A e
  have hc : c ≠ 0 := div_ne_zero (rho_ne hA hk e) (exp_pos _).ne'
  have h : Err 3 (fun n => Witness.ray k A n e * eps n - (a+b*eps n+c*eps n^2)) := by
    refine ((known_ray hA hk e).times (Err.basic 1)).eq ?_
    intro n hn
    change (_ - (a*n+b+c/n))*eps n^1 = _
    rw [eps]
    field_simp
  obtain ⟨d,hd⟩ := (ray_fourth hA hk e).refine_known h
  refine ⟨a,b,c,d,hc,hd.mul_n.eq ?_⟩
  intro n hn
  rw [model,eps]
  field_simp

end OddZeta.SingleRow

#lint+ docBlameThm

