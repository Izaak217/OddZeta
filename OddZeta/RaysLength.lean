module

import Batteries.Tactic.Lint
public import OddZeta.RaysFiniteType
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysLength · v0.3.1

Length optimization and the power-saving range for the common divisibility lattice.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Filter Finset Curve Topology


open Asym Real


variable {X C a c t σ γ : ℝ} {W : ℕ}

/-- The root of the common finite-type scale, before division by W. -/
def typedScale (X t a : ℝ) : ℝ := (X*t^a)^((a+1)⁻¹)

/-- Guaranteed lower exponent of the scale after division by W. -/
def typedGap (a γ σ : ℝ) : ℝ := (1-σ*a)/(a+1) - γ

/-- The range in the finite-type theorem is exactly a positive exponent. -/
theorem typedGap_pos (ha : 1 ≤ a) (hr : (a+1)*γ+a*σ < 1) :
    0 < typedGap a γ σ := by
  unfold typedGap
  exact sub_pos.mpr ((lt_div_iff₀ (by linarith : 0 < a+1)).mpr (by linarith))

/-- Exact powers in the width and modulus bounds. -/
theorem typedScale_lower (hx : 0 < X) (ha : 1 ≤ a) (hc : 0 < c)
    (hW : (W:ℝ) ≤ X^γ) (ht : c*X^(-σ) ≤ t) :
    (c^a)^((a+1)⁻¹)*X^(typedGap a γ σ)*W ≤ typedScale X t a := by
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have ht' : 0 < c*X^(-σ) := by positivity
  calc
    _ ≤ (c^a)^((a+1)⁻¹)*X^(typedGap a γ σ)*X^γ :=
      mul_le_mul_of_nonneg_left hW (by positivity)
    _ = (X*(c*X^(-σ))^a)^((a+1)⁻¹) := by
      rw [mul_assoc,← Real.rpow_add hx,typedGap,sub_add_cancel,
        Real.mul_rpow hc.le (by positivity),← Real.rpow_mul hx.le,mul_left_comm X,
        show X*X^(-σ*a)=X^(1+ -σ*a) by rw [Real.rpow_add hx,Real.rpow_one],
        Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hx.le,
        show (1+ -σ*a)*(a+1)⁻¹ = (1-σ*a)/(a+1) by ring]
    _ ≤ _ := Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht'.le ht ha'.le) hx.le) (by positivity)

/-- Round down the admissible length. Its loss is bounded by a fixed
multiple of the common modulus, independently of the coordinate count. -/
theorem typedScale_floor (hx : 0 < X) (ha : 1 ≤ a) (hC : 1 ≤ C)
    (ht : 0 < t) (hW : 0 < W) (hs : 8*C*W ≤ typedScale X t a) :
    ∃ L : ℕ, 8 ≤ L ∧ C*((W:ℝ)*L)^(a+1) ≤ X*t^a ∧
      typedScale X t a ≤ 2*C*W*L := by
  have ha' : 0 < a+1 := by linarith
  have hc := zero_lt_one.trans_le hC
  have hp : 0 < C*W := by positivity
  let z := typedScale X t a / (C*W)
  have hz : 8 ≤ z := (le_div_iff₀ hp).mpr (by simpa only [mul_assoc] using hs)
  let L := ⌊z⌋₊
  have hL : 8 ≤ L := Nat.le_floor (by simpa using hz)
  have hl : 8 ≤ (L:ℝ) := by exact_mod_cast hL
  have h₁ : C*(W*L:ℝ) ≤ typedScale X t a := by
    have he := (le_div_iff₀ hp).mp (show (L:ℝ) ≤ z from Nat.floor_le (by linarith))
    linarith only [he]
  have h₂ : z ≤ 2*L := by linarith only [hl,Nat.lt_floor_add_one z]
  refine ⟨L,hL,?_,?_⟩
  · calc
      _ ≤ C^(a+1)*((W:ℝ)*L)^(a+1) :=
        mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_one_le hC (by linarith)) (by positivity)
      _ = (C*(W*L:ℝ))^(a+1) := (Real.mul_rpow hc.le (by positivity)).symm
      _ ≤ (typedScale X t a)^(a+1) := Real.rpow_le_rpow (by positivity) h₁ ha'.le
      _ = _ := Real.rpow_inv_rpow (by positivity) ha'.ne'
  · have he := (div_le_iff₀ hp).mp h₂
    linarith only [he]

/-- The threshold for rounding holds uniformly on the entire polynomial
range in the theorem. -/
theorem typedScale_eventually (ha : 1 ≤ a) (hc : 0 < c) (C : ℝ)
    (hr : (a+1)*γ+a*σ < 1) :
    ∀ᶠ X : ℝ in atTop, ∀ {W : ℕ} {t : ℝ}, (W:ℝ) ≤ X^γ → c*X^(-σ) ≤ t →
      8*C*W ≤ typedScale X t a := by
  have hb : 0 < (c^a)^((a+1)⁻¹) := by positivity
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (typedGap_pos ha hr)).eventually
      (eventually_ge_atTop (8*C/(c^a)^((a+1)⁻¹)))] with X hx ht
  intro W t hw ht'
  have hs := (div_le_iff₀ hb).mp ht
  rw [mul_comm _ ((c^a)^((a+1)⁻¹))] at hs
  exact (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg W)).trans
    (typedScale_lower hx ha hc hw ht')

end OddZeta.GraphSieve
end

#lint+ docBlameThm
