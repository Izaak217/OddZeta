module

import Batteries.Tactic.Lint
public import OddZeta.PhaseHeights
public import OddZeta.PhaseRankChord
public import OddZeta.PhaseMeasure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseConic · v0.3.1

A uniform four-point cap at every fixed offset.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Filter Finset Real Asym Asym.Ray SingleRow
open scoped Topology


/-- Five distinct orders cannot give five integral points satisfying the
cubic-precision bound at the same offset in one power window. -/
theorem no_five (h : LogTwoMeasure) :
    ∀ᶠ M : ℕ in atTop, ∀ᶠ Z : ℝ in atTop,
      ∀ {b c d : ℝ} {n m : Fin 5 → ℤ},
      Sizes Z (Z^M) (Ray.slope 1 4) c d →
      (∀ i, Close Z (Z^M) (Ray.slope 1 4) b c d (n i) (m i)) →
      ¬ Function.Injective n := by
  filter_upwards [chord h,exclude_quadratic h] with M hc he
  filter_upwards [hc,he] with Z hc' he'
  intro b c d n m hs hp hn
  obtain ⟨ha,hb,hd⟩ := he' (minor n m 3) (minor n m 4) (minor n m 5)
    (minor_height hs hp (by decide)) (minor_height hs hp (by decide)) (minor_height hs hp (by decide)) (minor_small hs hp)
  obtain ⟨j,hj,hne⟩ := hc' hs hp hn
  rcases (show j=3 ∨ j=4 ∨ j=5 by omega) with rfl|rfl|rfl
  · exact hne ha
  · exact hne hb
  · exact hne hd

end OddZeta.Search.Phase
end

#lint+ docBlameThm
