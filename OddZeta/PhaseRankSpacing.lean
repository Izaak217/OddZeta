module

import Batteries.Tactic.Lint
public import OddZeta.PhaseColumns
public import OddZeta.RaysTypedGrid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseRankSpacing · v0.3.1

Separation of integer indices at one offset using the fixed-degree measure.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Finset Matrix

open Asym Filter

namespace Conic

/-- A one-coordinate finite-type estimate for the seventh-order slope
where only the coefficient of the slope enters the height. -/
theorem seventh_linear (h : LogTwoMeasure) :
    ∃ C a : ℝ, 0 < C ∧ 1 ≤ a ∧ ∀ q : ℤ, q ≠ 0 → ∀ p : ℤ,
      1 ≤ C * |(q:ℝ)|^a * |(q:ℝ)*Ray.slope 1 4-p| := by
  obtain ⟨a,ha,ht⟩ := GraphSieve.typed_slopes (k:=fun _ : Unit => 4) h
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ => by decide)
  obtain ⟨C,hC,hs⟩ := ht.separated
  refine ⟨C,a,hC,ha,?_⟩
  intro q hq p
  have he : (q.natAbs:ℝ) = |(q:ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
  have hn : (fun _ : Unit => q) ≠ 0 := fun h' => hq (congrFun h' ())
  have hu := hs q.natAbs (Int.natAbs_pos.mpr hq) _ hn
    (fun _ => by rw [he]; linarith [abs_nonneg (q:ℝ)])
  rw [Ray.slope_one]
  have hv : 1 ≤ C*|(q:ℝ)|^a*distZ ((q:ℝ)*kappa 4) := by
    simpa only [freq,he,Fintype.sum_unique] using hu
  exact hv.trans (mul_le_mul_of_nonneg_left (distZ_le _ p) (by positivity))

variable {a C Z X k b c d : ℝ} {M : ℕ} {n n' m m' : ℤ}

/-- The order-one phase displacement is incompatible with any nonzero
short integer difference once the power M exceeds the fixed threshold. -/
theorem short_loss (hM : 5*a+3 ≤ M) (hz : 1 ≤ Z) (hc : 2*C < Z) :
    C*(Z^5)^a*(2*Z^2 / Z^M) < 1 := by
  have hz' := zero_lt_one.trans_le hz
  rw [← mul_div_assoc,div_lt_one (by positivity)]
  calc
    _ = 2*C*Z^((5:ℝ)*a+2) := by
      rw [Real.rpow_add hz',Real.rpow_mul hz'.le,Real.rpow_two,
        show Z^(5:ℝ) = Z^5 by norm_cast]
      ring
    _ < Z*Z^((5:ℝ)*a+2) := mul_lt_mul_of_pos_right hc (by positivity)
    _ = Z^((5:ℝ)*a+3) := by
      rw [show (5:ℝ)*a+3=1+(5*a+2) by ring,Real.rpow_add hz' 1 (5*a+2),Real.rpow_one]
    _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hz hM).trans_eq (Real.rpow_natCast _ M)

/-- Subtraction removes the intercept without any size bound on it. -/
theorem difference (s : Sizes Z X k c d)
    (p : Close Z X k b c d n m) (p' : Close Z X k b c d n' m') :
    |((n-n':ℤ):ℝ)*k - ((m-m':ℤ):ℝ)| ≤ 2*Z^2/X := by
  rw [Int.cast_sub,Int.cast_sub,show ((n:ℝ)-n')*k - ((m:ℝ)-m') =
    ((m':ℝ)-k*n'-b)-((m:ℝ)-k*n-b) by ring]
  exact (abs_sub _ _).trans ((add_le_add (residual s p').1 (residual s p).1).trans_eq (by ring))

/-- Every pair of distinct integer indices in the common restored window
is separated by more than the fifth power of the slow parameter. -/
theorem spaced (h : LogTwoMeasure) :
    ∀ᶠ M : ℕ in atTop, ∀ᶠ Z : ℝ in atTop, ∀ {b c d : ℝ} {n n' m m' : ℤ},
      Sizes Z (Z^M) (Ray.slope 1 4) c d →
      Close Z (Z^M) (Ray.slope 1 4) b c d n m →
      Close Z (Z^M) (Ray.slope 1 4) b c d n' m' →
      n ≠ n' → Z^5 < |(n:ℝ)-n'| := by
  obtain ⟨C,a,hC,ha,he⟩ := seventh_linear h
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (5*a+3))] with M hM
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_gt_atTop (2*C)] with Z hz hc
  intro b c d n n' m m' s p p' hn
  have hz' := zero_lt_one.trans_le hz
  by_contra! hq
  have hq' : |((n-n':ℤ):ℝ)| ≤ Z^5 := by rwa [Int.cast_sub]
  have h₁ := he (n-n') (sub_ne_zero.mpr hn) (m-m')
  have h₂ := difference s p p'
  refine (short_loss hM hz hc).not_ge (h₁.trans ?_)
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) hq' (zero_le_one.trans ha)) hC.le)
    h₂ (abs_nonneg _) (by positivity)

end Conic

end OddZeta.Search.Phase
end

#lint+ docBlameThm
