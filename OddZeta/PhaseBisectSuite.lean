module

import Batteries.Tactic.Lint
public import OddZeta.PhaseBisectExpand
public import OddZeta.PhaseBisectBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseBisectSuite · v0.3.1

A single search specification with all unconditional step and label bounds.
-/

@[expose] public section

section
namespace OddZeta.Search.Phase.Bisect

open Finset

namespace Signal

/-- Bound the label radius with any common bound on the three reciprocal terms. -/
theorem width_le {f : Signal} {B : ℚ} (hγ : |f.γ| ≤ B) (hd : |f.d| ≤ B) (he : |f.e| ≤ B) :
    f.width ≤ 3+3*B := by
  unfold width
  linarith

/-- Exact list, absence of repetitions, continued-fraction update bound,
label bound, compressed tile bound and total number of binary-search probes.
The final expansion is output-sensitive and is not counted among the probes. -/
theorem search_spec (f : Signal) {X : ℕ} (hX : 0 < X) :
    (∀ n m, (n,m) ∈ f.enumerate X ↔ X < n ∧ n ≤ 2*X ∧ f.passes n m) ∧
    (f.enumerate X).Nodup ∧
    (run X (Nat.clog 2 X) (start f.α)).2 ≤ 2*Nat.clog 2 X ∧
    ((f.labels (f.fast X).q).length : ℚ) ≤ 2*f.width+1 ∧
    ((f.fast X).tiles.length : ℚ) ≤ (2*f.width+1)*512 ∧
    (f.allProbes X : ℚ) ≤ (2*f.width+1)*(511*Nat.clog 2 (2*X+1)) :=
  ⟨f.enumerate_spec hX,f.enumerate_nodup hX,run_cost _ _ _,f.labels_length _,
    f.fast_length X,f.probes_bound X⟩

/-- If the reciprocal coefficients have magnitude at most B, every occurrence
of the label count can be replaced by the explicit bound seven plus six B. -/
theorem search_bounds (f : Signal) (X : ℕ) {B : ℚ}
    (hγ : |f.γ| ≤ B) (hd : |f.d| ≤ B) (he : |f.e| ≤ B) :
    ((f.labels (f.fast X).q).length:ℚ) ≤ 7+6*B ∧
    ((f.fast X).tiles.length:ℚ) ≤ (7+6*B)*512 ∧
    (f.allProbes X:ℚ) ≤ (7+6*B)*(511*Nat.clog 2 (2*X+1)) := by
  have hw : 2*f.width+1 ≤ 7+6*B := by linarith only [width_le hγ hd he]
  exact ⟨(f.labels_length _).trans hw,
    (f.fast_length X).trans (mul_le_mul_of_nonneg_right hw (by norm_num)),
    (f.probes_bound X).trans (mul_le_mul_of_nonneg_right hw (by positivity))⟩

end Signal

end OddZeta.Search.Phase.Bisect
end

#lint+ docBlameThm
