module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SearchPrimeRanges
/-! # OddZeta.SearchPrimeStrict · v0.3.1 -/

@[expose] public section

namespace OddZeta.Search
open Finset Real

open Filter

/-- Symmetric rational supporting line for the normalized weight. -/
theorem rate_near {x : ℝ} (hx : 0<x) :
    (x+1)*(1-0.693148) ≤ horizontalRate x := by
  have h := horizontal_support hx (by norm_num : (0:ℝ)<1)
  rw [one_add_one_eq_two,div_one] at h
  rw [horizontalRate]
  linarith only [h,log_two_lt_d9,mul_lt_mul_of_pos_left log_two_lt_d9 hx,hx]

/-- Rational supporting line at x = 2. The precision is sufficient
for the strict seven-tenths bound on the last interval. -/
theorem rate_far {x : ℝ} (hx : 0<x) :
    x+1-1.09862-0.40547*x ≤ horizontalRate x := by
  have h₁ : log (3:ℝ)<1.09862 := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤1.09862) 9)
    norm_num [sum_range_succ,Nat.factorial]
  have h₂ : log ((3:ℝ)/2)<0.40547 := by
    rw [log_lt_iff_lt_exp (by norm_num)]
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤0.40547) 6)
    norm_num [sum_range_succ,Nat.factorial]
  have h := horizontal_support hx (by norm_num : (0:ℝ)<2)
  rw [show (1:ℝ)+2=3 by norm_num] at h
  rw [horizontalRate]
  linarith only [h,h₁,mul_lt_mul_of_pos_left h₂ hx]

/-- The original logarithmic height exhibits the three stated strict
margins, uniformly at all starts within the strip. -/
theorem height_ranges :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n≤N → N<3*n →
      let y := log ((H n N:ℝ)/√(U n N:ℝ))/n
      (2*N≤3*n → 0.28<y) ∧
      (3*n≤2*N → N≤2*n → 0.31<y) ∧
      (2*n≤N → 0.70<y) := by
  filter_upwards [height_exponents (by norm_num : (0:ℝ)<0.0001),
    overlap_ranges (by norm_num : (0:ℝ)<0.0001),
    eventually_gt_atTop (0:ℕ)] with n h hw hn
  intro N hl hu
  have hn' := Nat.cast_pos (α:=ℝ) |>.mpr hn
  have h₁ := (h N hl hu).2.2
  obtain ⟨h₂,h₃,h₄⟩ := hw N hl hu
  have h₅ : 1≤(N:ℝ)/n := (one_le_div hn').mpr (Nat.cast_le.mpr hl)
  have hx : 0<(N:ℝ)/n := zero_lt_one.trans_le h₅
  dsimp only
  refine ⟨fun hs => ?_,fun hs ht => ?_,fun hs => ?_⟩
  · linarith only [h₁,h₂ hs,h₅,rate_near hx,log_two_lt_d9]
  · have ht' : 3/2 ≤ (N:ℝ)/n := by
      rw [le_div_iff₀ hn']
      have h₆ : 3*(n:ℝ)≤2*N := by exact_mod_cast hs
      linarith only [h₆]
    linarith only [h₁,h₃ ht,ht',rate_near hx,log_two_lt_d9]
  have ht' : 2 ≤ (N:ℝ)/n := (le_div_iff₀ hn').mpr (by exact_mod_cast hs)
  linarith only [h₁,h₄,ht',rate_far hx,log_two_lt_d9]

end OddZeta.Search

#lint+ docBlameThm

