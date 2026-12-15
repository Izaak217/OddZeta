module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowCoverMean
public import OddZeta.SingleRowMeanRows
/-! # OddZeta.SingleRowLocalMean · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Filter

/-- Exact conversion from the local width to the requested power scale. -/
theorem width_quotient {X : ℝ} (hx : 0<X) (hl : 0<log X) :
    X/meanWidth X = (cube X)^2*cube (log X) := by
  have hh : 0 < meanWidth X := cube_pos (by positivity)
  have h : meanWidth X*cube (log X) = cube X := by
    rw [meanWidth,← cube_mul (by positivity) hl.le,div_mul_cancel₀ _ hl.ne']
  rw [div_eq_iff hh.ne',mul_assoc,mul_comm (cube (log X)),h,← pow_succ,cube_pow hx.le]

/-- The integral-interval sum of the residual weight on any subinterval
of the stated minimum length. -/
theorem local_mass {X a L k e : ℕ} (hx : 1<X) (hX : 120 ≤ log X) (he : e≤1)
    (ha : X ≤ a) (hl : a+L ≤ 2*X) (hh : meanWidth X ≤ L) :
    ∑ n ∈ Ico a (a+L), mass (omitted k e X n) ≤
      4*blockConstant*L*(cube X)^2*cube (log X) := by
  have hb : 0 < blockConstant := by
    have h₁ := overlap_pos 1 (by norm_num : (0:ℝ) ≤ 1)
    have h₂ := log_nonneg (by norm_num : (1:ℝ)≤4)
    unfold blockConstant
    positivity
  have hi : Ico a (a+L) ⊆ Ico X (2*X) := Ico_subset_Ico ha hl
  have h₁ := (mean_width (by exact_mod_cast hx.le : 1 ≤ (X:ℝ)) hX).1
  have hsub : ∀ n, omitted k e X n ⊆ failed k 1 e n :=
    fun _ _ h => (mem_inter.mp (mem_sdiff.mp h).1).1
  refine (sum_le_sum (s:=Ico a (a+L)) (fun n _ => mass_mono (hsub n))).trans ?_
  refine (cover_mean h₁ hh (by positivity : 0≤blockConstant*X)
    (fun I hI hc hd => short_mass (k:=k) hx hX he (hI.trans hi) hc hd)).trans_eq ?_
  calc
    _ = 4*blockConstant*L*((X:ℝ)/meanWidth X) := by ring
    _ = _ := by rw [width_quotient (by positivity) (by linarith)]; ring

/-- The local mean for any subinterval of [X,2X) of length at least
(X/log X)^(1/3), with the original supremum D(n). -/
theorem diagonal_local {k : ℕ} (hk : 0<k) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ e : ℕ, e≤1 →
      ∀ a L : ℕ, X≤a → a+L ≤ 2*X → ((X:ℝ)/log X)^((1:ℝ)/3) ≤ L →
        (∑ n ∈ Ico a (a+L), diagDeviation k e n)/L ≤
          C*(X:ℝ)^((2:ℝ)/3)*(log X)^((1:ℝ)/3) := by
  obtain ⟨U,hu,h⟩ := mean_rows hk
  have hb : 0 < blockConstant := by
    have h₁ := overlap_pos 1 (by norm_num : (0:ℝ) ≤ 1)
    have h₂ := log_nonneg (by norm_num : (1:ℝ)≤4)
    unfold blockConstant
    positivity
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨U+4*blockConstant*((k:ℝ)+5),by positivity,?_⟩
  filter_upwards [h,ht.eventually (eventually_ge_atTop (120:ℝ)),eventually_gt_atTop (1:ℕ)]
    with X hX hlog hx
  intro e he a L ha hl hh
  change meanWidth X ≤ L at hh
  have hL : (0:ℝ)<L := (cube_pos (div_pos (by positivity)
    (by linarith : 0<log X))).trans_le hh
  have hi : Ico a (a+L) ⊆ Ico X (2*X) := Ico_subset_Ico ha hl
  rw [div_le_iff₀ hL,← cube_sq (by positivity)]
  refine (sum_le_sum (s:=Ico a (a+L)) (fun n hn => (hX e he n (hi hn)).1)).trans ?_
  rw [sum_add_distrib,sum_const,Nat.card_Ico,Nat.add_sub_cancel_left,nsmul_eq_mul,← mul_sum]
  have hm := local_mass (k:=k) hx hlog he ha hl hh
  have h1 := mul_le_mul_of_nonneg_left (cube_one (by linarith : 1 ≤ log X))
    (by positivity : 0≤ L*(U*(cube X)^2))
  change _ ≤ (U+4*blockConstant*((k:ℝ)+5))*(cube X)^2*cube (log X)*L
  linarith only [h1,mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ)≤k+5)]

end OddZeta.SingleRow

#lint+ docBlameThm

