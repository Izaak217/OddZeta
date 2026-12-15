module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowReal
/-! # OddZeta.SingleRowRealMean · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Filter

/-- Nonnegativity of the actual supremum used in all mean bounds. -/
theorem diag_nonneg (k e n : ℕ) : 0 ≤ diagDeviation k e n :=
  Real.iSup_nonneg fun _ => abs_nonneg _

/-- The dyadic mean bound for every sufficiently large real X. -/
theorem diagonal_mean_real {k : ℕ} (hk : 0<k) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop, ∀ e : ℕ, e≤1 →
      ∑ n ∈ realInterval X (2*X), diagDeviation k e n ≤ C*X^((5:ℝ)/3) := by
  obtain ⟨U,hU,h⟩ := diagonal_mean hk
  refine ⟨U*2^((5:ℝ)/3),by positivity,?_⟩
  filter_upwards [eventually_ceiling h,eventually_ge_atTop (1:ℝ)] with X hX hx
  intro e he
  have h₀ : (⌈X⌉₊:ℝ)≤2*X := by
    linarith only [hx,Nat.ceil_lt_add_one (by linarith : 0≤X)]
  have h₁ := Real.rpow_le_rpow (Nat.cast_nonneg _) h₀ (by norm_num : (0:ℝ)≤5/3)
  rw [Real.mul_rpow (by norm_num) (by linarith)] at h₁
  refine (sum_le_sum_of_subset_of_nonneg (real_cover X)
    (fun n _ _ => diag_nonneg k e n)).trans ((hX e he).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h₁ hU.le

/-- Below the cube-root threshold the trivial block cardinality is
already no larger than the proposed cubic bound. -/
theorem small_threshold {Y Δ : ℝ} (hy : 0≤Y) (hd : 0<Δ) (ht : Δ≤Y^((2:ℝ)/3)) :
    Y ≤ (Y/Δ)^3 := by
  rw [← cube_sq hy] at ht
  have h : Δ^3 ≤ Y^2 := calc
    _ ≤ ((cube Y)^2)^3 := pow_le_pow_left₀ hd.le ht _
    _ = ((cube Y)^3)^2 := by ring
    _ = _ := by rw [cube_pow hy]
  rw [div_pow,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left h hy).trans_eq (by ring)

/-- The exceptional-count estimate for the double grid can be extended
down to every positive threshold on integer blocks. -/
theorem diagonal_tail_all {k : ℕ} (hk : 0<k) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ e : ℕ, e≤1 →
      ∀ Δ : ℝ, 0<Δ → Δ≤X →
        ((diagBad k e X Δ).card:ℝ) ≤ C*(X/Δ)^3*(1+log (X/Δ)) := by
  obtain ⟨U,hU,h⟩ := diagonal_tail hk
  refine ⟨U+1,by positivity,?_⟩
  filter_upwards [h] with X hX
  intro e he Δ hd hu
  have hl := log_nonneg ((one_le_div hd).mpr hu)
  rcases le_total ((X:ℝ)^((2:ℝ)/3)) Δ with ht | ht
  · refine (hX e he Δ ht hu).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show U≤U+1 by linarith) (by positivity)) (by positivity)
  have hsub : diagBad k e X Δ ⊆ Ico X (2*X) := filter_subset _ _
  have hc := card_le_card hsub
  rw [Nat.card_Ico,show 2*X-X=X by omega] at hc
  refine (Nat.cast_le.mpr hc).trans ((small_threshold (by positivity) hd ht).trans ?_)
  exact (le_mul_of_one_le_left (by positivity) (by linarith : 1≤U+1)).trans
    (le_mul_of_one_le_right (by positivity) (by linarith))

/-- The exceptional-count estimate for the double grid on real blocks,
including every positive threshold up to X. -/
theorem diagonal_tail_real {k : ℕ} (hk : 0<k) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop, ∀ e : ℕ, e≤1 →
      ∀ Δ : ℝ, 0<Δ → Δ≤X →
        ((realBad (diagDeviation k e) X Δ).card:ℝ) ≤ C*(X/Δ)^3*(1+log (X/Δ)) := by
  obtain ⟨U,hU,h⟩ := diagonal_tail_all hk
  refine ⟨16*U,by positivity,?_⟩
  filter_upwards [eventually_ceiling h,eventually_ge_atTop (1:ℝ)] with X hX hx
  intro e he Δ hd hu
  have h₀ : realBad (diagDeviation k e) X Δ ⊆ diagBad k e ⌈X⌉₊ Δ :=
    filter_subset_filter _ (real_cover X)
  refine (Nat.cast_le.mpr (card_le_card h₀)).trans
    ((hX e he Δ hd (hu.trans (Nat.le_ceil X))).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (real_tail_factor hx hd hu) hU.le]

end OddZeta.SingleRow

#lint+ docBlameThm

