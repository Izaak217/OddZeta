module

import Batteries.Tactic.Lint
public import OddZeta.SearchExecutable
public import OddZeta.SearchPrimeMargin
public import OddZeta.WitnessPhase
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchAnchor · v0.3.1

An independent rational anchor and an unconditional executable correction search. One extra row at the same order works for every start.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

open Kernel Filter

/-- A rational surrogate for all starts at once, using the same comparison
row throughout the order. -/
def trialPhase (n N : ℕ) : ℚ := (Q n:ℚ) * (row 4 n (2*n) - row 4 n N)

/-- The anchor used in this independent implementation. -/
def anchor (n N : ℕ) : ℤ := round (trialPhase n N)

/-- The entire error of the trial phase is independent of the tested start. -/
theorem trialPhase_eq (n N : ℕ) :
    |phase n N - (trialPhase n N:ℝ)| =
    |Witness.ray 4 1 n 0 - (Witness.rayTrial 4 1 2 n:ℝ)| := by
  have he : (-1:ℝ)^n * (phase n N - (trialPhase n N:ℝ)) =
      Witness.ray 4 1 n 0 - (Witness.rayTrial 4 1 2 n:ℝ) := by
    simp only [phase, trialPhase, row_eq, R7, Witness.ray, Witness.rayTrial,
      Rat.cast_mul, Rat.cast_natCast, Rat.cast_sub, Witness.signedGrid_one, Q_grid,
      Nat.add_zero]
    ring
  rw [← he, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- The rational anchor lies within three quarters of the true phase,
uniformly in every starting point. No independence assumption is used. -/
theorem anchor_bound :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, |phase n N - anchor n N| ≤ 3/4 := by
  have ht := (Witness.ray_error 4 1 (by decide : 1 < 2)).limit.abs
  rw [abs_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with n hn
  intro N
  rw [anchor, ← Rat.round_cast (α := ℝ)]
  apply (abs_sub_le _ (trialPhase n N:ℝ) _).trans
  rw [trialPhase_eq]
  exact (add_le_add (le_of_lt hn) (abs_sub_round _)).trans (by norm_num)

/-- Executable correction search with the rational anchor supplied internally. -/
def candidatesAt (n N : ℕ) : Finset ℤ := corrections n N (anchor n N)

/-- The search outputs at most two integers at every starting point. -/
theorem candidatesAt_card (n N : ℕ) : (candidatesAt n N).card ≤ 2 :=
  corrections_card _ _ _

/-- All true solutions in the search region are eventually returned, uniformly
over the start and the unrestricted signed integer correction. -/
theorem candidatesAt_complete :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n ≤ N → N < 3*n → ∀ a : ℤ,
      cost n N a ≤ Real.exp ((n:ℝ)/4) → a ∈ candidatesAt n N := by
  filter_upwards [eventually_gt_atTop (0:ℕ),anchor_bound,height_margin] with n hn ha hh
  exact fun N hN hN' _ h => corrections_complete hn (ha N) (hh N hN hN') h

end OddZeta.Search

#lint+ docBlameThm
