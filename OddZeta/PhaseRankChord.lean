module

import Batteries.Tactic.Lint
public import OddZeta.PhaseRank
public import OddZeta.PhaseRankSpacing
public import OddZeta.PhaseRankNoLine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseRankChord · v0.3.1

The five-point conic on the actual seventh-order restored window.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Finset Matrix

open Asym Filter

/-- The fixed-degree measure forces all five-point determinants to have
a nonzero quadratic cofactor, uniformly in the offset data once M is
large. Only the inverse-cube error and the stated coefficient bounds enter. -/
theorem chord (h : LogTwoMeasure) :
    ∀ᶠ M : ℕ in atTop, ∀ᶠ Z : ℝ in atTop,
      ∀ {b c d : ℝ} {n m : Fin 5 → ℤ},
      Sizes Z (Z^M) (Ray.slope 1 4) c d →
      (∀ i, Close Z (Z^M) (Ray.slope 1 4) b c d (n i) (m i)) →
      Function.Injective n →
      ∃ j : Fin 6, 3 ≤ j.val ∧ (sixRows n m (Pi.single j 1)).det ≠ 0 := by
  filter_upwards [Conic.spaced h,eventually_ge_atTop (3:ℕ)] with M hm hM
  filter_upwards [hm,eventually_ge_atTop (1:ℝ)] with Z hs hz
  intro b c d n m s p hn
  apply conic_nonzero
  intro i j k hij hik hjk
  have h₁ := hs s (p j) (p i) (hn.ne hij.symm)
  have h₂ := hs s (p k) (p i) (hn.ne hik.symm)
  have h₃ := hs s (p k) (p j) (hn.ne hjk.symm)
  have he := Conic.no_line s (pow_le_pow_right₀ hz hM) (p i) (p j) (p k) h₁ h₂ h₃
  exact_mod_cast he

end OddZeta.Search.Phase
end

#lint+ docBlameThm
