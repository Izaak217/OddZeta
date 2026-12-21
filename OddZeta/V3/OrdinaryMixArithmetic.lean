module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixRefinement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixArithmetic · v3.0.0

Certified interval arithmetic for sums, negatives and products.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Bracket

variable {f g : Stream} {x y : ℝ}

/-- Every supplied enclosure yields a stream of certified intervals. -/
theorem read_converges {e : Enclosure} (h : Brackets x e) : Converges (read e) x := by
  have hr : Tendsto (fun n => (((read e n).radius):ℝ)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
        tendsto_natCast_atTop_atTop
    simp only [read,one_div,Rat.cast_inv,Rat.cast_one,Rat.cast_add,Rat.cast_natCast]
    exact ht.inv_tendsto_atTop
  have hb (n : ℕ) : |x - ((read e n).center:ℝ)| ≤ ((read e n).radius:ℝ) := by
    obtain ⟨hl,hu,hd⟩ := h (n+1) (Nat.succ_pos _)
    rw [read]
    simp only [abs_of_nonneg (sub_nonneg.mpr hl)]
    apply (sub_le_sub hu le_rfl).trans
    have he := (Rat.cast_le (K := ℝ)).mpr hd
    simp only [Rat.cast_sub,Nat.cast_add,Nat.cast_one] at he
    exact he
  refine ⟨fun n _ => hb n,.of_forall fun _ => rfl,?_,hr⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hr
  rw [Real.norm_eq_abs,abs_sub_comm]
  exact hb n

/-- Exact rational inputs are convergent. -/
theorem rat_converges (q : ℚ) : Converges (rat q) q := by
  constructor <;> simp [rat]

/-- The interval sum is convergent. -/
theorem Converges.add (hf : Converges f x) (hg : Converges g y) :
    Converges (Bracket.add f g) (x+y) := by
  constructor
  · intro n hn
    simp only [Bracket.add,Bool.and_eq_true] at hn
    simp only [Bracket.add,Rat.cast_add,add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (hf.bound n hn.1) (hg.bound n hn.2))
  · filter_upwards [hf.good,hg.good] with n h h'
    simp [Bracket.add,h,h']
  · simpa only [Bracket.add,Rat.cast_add] using hf.center.add hg.center
  · simpa only [Bracket.add,Rat.cast_add,add_zero] using hf.radius.add hg.radius

/-- The negative of a convergent stream is convergent. -/
theorem Converges.neg (hf : Converges f x) : Converges (Bracket.neg f) (-x) := by
  refine ⟨?_,hf.good,?_,hf.radius⟩
  · intro n hn
    simp only [Bracket.neg,Rat.cast_neg,neg_sub_neg,abs_sub_comm ((f n).center:ℝ) x]
    exact hf.bound n hn
  · simpa only [Bracket.neg,Rat.cast_neg] using hf.center.neg

/-- Error propagation for a product of two approximations. -/
theorem product_bound {a b r s : ℝ} (h : |x-a| ≤ r) (h' : |y-b| ≤ s) :
    |x*y-a*b| ≤ r*s + r * |b| + |a| * s := by
  rw [show x*y-a*b=(x-a)*(y-b)+(x-a)*b+a*(y-b) by ring]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h))
      (mul_le_mul_of_nonneg_right h (abs_nonneg _))
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h' (abs_nonneg _)

/-- Interval products require no sign assumptions. -/
theorem Converges.mul (hf : Converges f x) (hg : Converges g y) :
    Converges (Bracket.mul f g) (x*y) := by
  constructor
  · intro n hn
    simp only [Bracket.mul,Bool.and_eq_true] at hn
    simp only [Bracket.mul,Rat.cast_add,Rat.cast_mul,Rat.cast_abs]
    exact product_bound (hf.bound n hn.1) (hg.bound n hn.2)
  · filter_upwards [hf.good,hg.good] with n h h'
    simp [Bracket.mul,h,h']
  · simpa only [Bracket.mul,Rat.cast_mul] using hf.center.mul hg.center
  · simpa only [Bracket.mul,Rat.cast_mul,Rat.cast_add,Rat.cast_abs,zero_mul,mul_zero,add_zero]
      using ((hf.radius.mul hg.radius).add (hf.radius.mul hg.center.abs)).add
        (hf.center.abs.mul hg.radius)

end Bracket

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
