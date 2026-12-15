module

import Batteries.Tactic.Lint
public import OddZeta.PhaseBisectResidues
public import OddZeta.PhaseBisectSeek
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseBisectWindow · v0.3.1

The exact half-open search interval for each progression.
-/

@[expose] public section

section
namespace OddZeta.Search.Phase.Bisect

open Finset

/-- First parameter at which the progression lies strictly above X. -/
def after (X q : ℕ) (a j : ℤ) : ℕ := (X-residue q a j)/q+1

/-- The strict lower comparison is exact on the whole relevant range. -/
theorem after_le {X q : ℕ} (hq : 0 < q) (hu : q ≤ X) (a j : ℤ) (t : ℕ) :
    after X q a j ≤ t ↔ X < index q a j t := by
  have := residue_lt hq a j
  rw [after,Nat.succ_le_iff,Nat.div_lt_iff_lt_mul hq,index,mul_comm t]
  omega

/-- The dyadic window translates to a half-open interval in the parameter. -/
theorem window_iff {X q : ℕ} (hq : 0 < q) (hu : q ≤ X) (a j : ℤ) (t : ℕ) :
    after X q a j ≤ t ∧ t < after (2*X) q a j ↔
      X < index q a j t ∧ index q a j t ≤ 2*X := by
  rw [after_le hq hu,← not_le (a:=after (2*X) q a j),after_le hq (by omega : q ≤ 2*X),not_lt]

/-- A common logarithmic depth bound, including empty progressions. -/
theorem window_depth (X q : ℕ) (a j : ℤ) :
    fuel (after X q a j) (after (2*X) q a j) ≤ Nat.clog 2 (2*X+1) := by
  apply Nat.clog_mono_right
  unfold after
  rw [Nat.add_sub_add_right]
  exact Nat.add_le_add_right ((Nat.sub_le _ _).trans
    ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))) _

end OddZeta.Search.Phase.Bisect
end

#lint+ docBlameThm
