module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixCodes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixApplications · v3.0.0

Single entrances for the four actual mixed examples. Each combines
ordinary period membership, initial independence, real and integer block
extrema, denominator rates and a verified finite rational selector.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Examples

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {d : ℕ} {l : ι → Coordinate} {c : ι → Code}

/-- A complete real-block and integer-block result for a named program. -/
structure Application (d : ℕ) (l : ι → Coordinate) (c : ι → Code) : Prop where
  /-- Sharp simultaneous infima over real blocks and the selected rows. -/
  sharp : Selected d l
  /-- Every supplied precision routine is certified. -/
  valid : Valid l c
  /-- Actual finite computation on sufficiently large integral blocks. -/
  output : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    Row d l X ε (solve c X) ∧ Cleared l ε (solve c X)
  /-- The rational outputs are the actual corrected fractions. -/
  rational : ∀ X : ℕ, fractions c X = ((solve c X).1,fun i =>
    corrected (l i) (solve c X).1 0 ((solve c X).2 i))

/-- Package the analytic result with the executable selector. -/
theorem Selected.application (h : Selected d l) (hc : Valid l c) :
    Application d l c :=
  ⟨h,hc,fun _ he => h.programs hc he,hc.fractions_eq⟩

/-- The opening result and the three-coordinate example from the small
fixed-line input alone, in addition to the subspace theorem. -/
theorem opening (C : CoordinateSubspace) {T : RowTheory Gamma ℚ_[2]}
    (H : PrimeLogs.GeometricInput T) (test : T.FixedLine) :
    Application 2 pair code2 ∧ Application 3 triple code3 ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ D : Set ℕ, 0 ∈ D →
      X^(-(1/2:ℝ)-ε) ≤ sInf (openingCosts X D) ∧
        sInf (openingCosts X D) ≤ X^(-(1/2:ℝ)+ε) := by
  obtain ⟨h₂,h₃⟩ := small C H test
  exact ⟨h₂.application code2_valid,h₃.application code3_valid,fun _ he => h₂.opening he⟩

/-- The two-, three- and five-coordinate examples from the ordinary
comparison. No binary path or elliptic test is used here. -/
theorem ordinary (C : CoordinateSubspace) (A : Character.Systems)
    (t : ∀ p s, (A.rows p s).FixedLine) (L : Lerch.Canonical.DirectOrdinary) :
    Application 2 pair code2 ∧ Application 3 triple code3 ∧ Application 5 five code5 := by
  obtain ⟨h₂,h₃⟩ := zeta_examples C A t
  exact ⟨h₂.application code2_valid,h₃.application code3_valid,
    (five_selected C A t L).application code5_valid⟩

/-- The four-coordinate example combining both parts of the theorem.
All four sampling programs, including the square chart of K(1/3),
are explicit rational computations. -/
theorem mixed (C : CoordinateSubspace) (A : Character.Systems)
    (t : ∀ p s, (A.rows p s).FixedLine) (L : Lerch.Canonical.DirectOrdinary)
    {G K : Type} [Group G] [Field K]
    (R : MvPolynomial (Fin 1) firstField → RowTheory G K)
    (test : ∀ p, (R p).FixedLine)
    (data : ∀ p, Nonempty (Binary.Test (R p) (fun _ => (double:ℂ)) p))
    (E : EllipticTests) : Application 4 four code4 :=
  (four_selected C A t L R test data E).application code4_valid

end Examples

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
