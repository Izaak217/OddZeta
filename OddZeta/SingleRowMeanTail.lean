module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowMeanRows
/-! # OddZeta.SingleRowMeanTail · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Filter

/-- Rows at which the supremum with the explicit theta center
reaches the specified threshold. -/
noncomputable def diagBad (k e X : ℕ) (Δ : ℝ) : Finset ℕ := by
  classical
  exact (Ico X (2*X)).filter fun n => Δ ≤ diagDeviation k e n

/-- Half the two-thirds threshold eventually absorbs any fixed
square-root error. -/
theorem sqrt_room (L : ℝ) :
    ∀ᶠ X : ℕ in atTop, L*√(X:ℝ) ≤ (X:ℝ)^((2:ℝ)/3)/2 := by
  filter_upwards [cube_room ((2*L)^2),eventually_gt_atTop (0:ℕ)] with X h hx
  rw [← cube_sq (by positivity),le_div_iff₀ (by norm_num : (0:ℝ)<2)]
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (sq_nonneg _)
  have hc := cube_pos (Nat.cast_pos (α:=ℝ) |>.mpr hx)
  have he := mul_le_mul_of_nonneg_right h hc.le
  calc
    _ = (2*L)^2*X := by rw [mul_pow,mul_pow,sq_sqrt (by positivity)]; ring
    _ = (2*L)^2*(cube X)^2*cube X := by rw [mul_assoc,← pow_succ,cube_pow (by positivity)]
    _ ≤ X*cube X := he
    _ = _ := by
      calc
        _ = (cube X)^3*cube X := by rw [cube_pow (by positivity)]
        _ = _ := by ring

/-- Changing a threshold from Δ to Δ/2 costs at most a factor sixteen
in the cubic tail. -/
theorem half_tail {X Δ : ℝ} (hd : 0<Δ) (hu : Δ≤X) :
    (X/(Δ/2))^3*(1+log (X/(Δ/2))) ≤ 16*(X/Δ)^3*(1+log (X/Δ)) := by
  have hx := hd.trans_le hu
  have hl := log_nonneg ((one_le_div hd).mpr hu)
  have hm : 1+log (2*(X/Δ)) ≤ 2*(1+log (X/Δ)) := by
    rw [log_mul (by norm_num) (by positivity)]
    linarith [log_two_lt_d9]
  rw [show X/(Δ/2)=2*(X/Δ) by field_simp]
  refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (2*(X/Δ))^3)).trans_eq ?_
  ring

/-- The entire stated tail for D(n), uniformly over e = 0,1. -/
theorem diagonal_tail {k : ℕ} (hk : 0<k) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ e : ℕ, e≤1 →
      ∀ Δ : ℝ, (X:ℝ)^((2:ℝ)/3) ≤ Δ → Δ ≤ X →
        ((diagBad k e X Δ).card:ℝ) ≤ C*(X/Δ)^3*(1+log (X/Δ)) := by
  obtain ⟨L,_,h⟩ := center_error
  obtain ⟨T,hT,hb⟩ := individual_rows hk one_pos (by norm_num : (0:ℝ) ≤ 1)
  have ht : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨16*T,by positivity,?_⟩
  filter_upwards [hb,sqrt_room L,ht.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_gt_atTop (0:ℕ)] with X hX hs hlog hx
  intro e he Δ hd hu
  have hd' : 0<Δ := lt_of_lt_of_le (by positivity) hd
  have he' : (e:ℝ) ≤ 1*log X := by linarith [show (e:ℝ) ≤ 1 by exact_mod_cast he]
  have hsub : diagBad k e X Δ ⊆ badRows k 1 e X (Δ/2) := by
    intro n hn
    obtain ⟨hn,ht⟩ := mem_filter.mp hn
    obtain ⟨hl,hh⟩ := mem_Ico.mp hn
    have hn' := hx.trans_le hl
    have hm := diag_sup (e:=e) (k:=k) hn' (h X n hn' hh _)
    exact mem_filter.mpr ⟨hn,by linarith only [hm,ht,hd,hs]⟩
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans
    ((hX e he' _ (half_pos hd') (by linarith)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (half_tail hd' hu) hT.le]

end OddZeta.SingleRow

#lint+ docBlameThm

