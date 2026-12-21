module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixArithmetic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixInverse · v3.0.0

Certified reciprocal refinement from a proof of nonvanishing.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Bracket

variable {f g : Stream} {x y : ℝ}

/-- Error of a reciprocal when the entire certified interval avoids zero. -/
theorem inverse_bound {a r : ℝ} (h : |x-a| ≤ r) (ha : r < |a|) :
    |x⁻¹-a⁻¹| ≤ r / ((|a|-r) * |a|) := by
  have hr : 0 ≤ r := (abs_nonneg _).trans h
  have h₁ : 0 < |a| := hr.trans_lt ha
  have h₂ : |a|-r ≤ |x| := by
    have hh := abs_sub_abs_le_abs_sub a x
    rw [abs_sub_comm a x] at hh
    linarith only [hh,h]
  have h₃ : 0 < |a|-r := sub_pos.mpr ha
  have hx : x ≠ 0 := abs_pos.mp (h₃.trans_le h₂)
  have hₐ : a ≠ 0 := abs_pos.mp h₁
  rw [← one_div,← one_div,div_sub_div _ _ hx hₐ,one_mul,mul_one,abs_div,abs_mul,abs_sub_comm]
  exact (div_le_div_of_nonneg_right h (by positivity)).trans
    (div_le_div_of_nonneg_left hr (mul_pos h₃ h₁) (mul_le_mul_of_nonneg_right h₂ h₁.le))

/-- For every nonzero denominator the rational separation test eventually
succeeds and the certified reciprocal radii tend to zero. -/
theorem Converges.inv (hf : Converges f x) (hx : x ≠ 0) :
    Converges (Bracket.inv f) x⁻¹ := by
  constructor
  · intro n hn
    simp only [Bracket.inv,Bool.and_eq_true,decide_eq_true_eq] at hn
    simp only [Bracket.inv,Rat.cast_inv,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_abs]
    exact inverse_bound (hf.bound n hn.1)
      (by simpa only [Rat.cast_abs] using (Rat.cast_lt (K := ℝ)).mpr hn.2)
  · filter_upwards [hf.good,hf.radius.eventually_lt hf.center.abs (abs_pos.mpr hx)]
      with n hg h
    simp only [Bracket.inv,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨hg,(Rat.cast_lt (K := ℝ)).mp ?_⟩
    rw [Rat.cast_abs]
    exact h
  · simpa only [Bracket.inv,Rat.cast_inv] using hf.center.inv₀ hx
  · have h₁ : (|x|-0) * |x| ≠ 0 := by rw [sub_zero]; positivity
    simpa only [Bracket.inv,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_abs,zero_div,Pi.div_def]
      using hf.radius.div ((hf.center.abs.sub hf.radius).mul hf.center.abs) h₁

/-- Division by a nonzero represented denominator gives arbitrarily
accurate rational enclosures. The nonzero proof does not supply a
numerical lower bound. -/
theorem Converges.quotient (hf : Converges f x) (hg : Converges g y) (hy : y ≠ 0) :
    Converges (Bracket.mul f (Bracket.inv g)) (x/y) := by
  rw [div_eq_mul_inv]
  exact hf.mul (hg.inv hy)

end Bracket

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
