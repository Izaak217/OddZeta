module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixSharp
public import OddZeta.V3.OrdinaryMixZeta
public import OddZeta.V3.OrdinaryMixFour
public import OddZeta.V3.OrdinaryMixFive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixExamples · v3.0.0

The lists in the selection argument and the five-coordinate example.
The comparison and fixed-line inputs are separate from the approximation assumption.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Examples

open Asym.Ray

/-- Zeta family labels before passing to the general ordinary notation. -/
def originalPair : Fin 2 → Label :=
  ![.inr ⟨7,by decide,by decide⟩,.inl (⟨2,Nat.prime_two⟩,⟨4,by decide⟩)]

/-- Earlier labels for all three entries, with the ternary grid first. -/
def originalTriple : Option (Fin 2) → Label
  | none => .inl (⟨3,Nat.prime_three⟩,⟨4,by decide⟩)
  | some i => originalPair i

/-- No larger comparison is needed for the original two and three
coordinates of the selection argument. -/
theorem small (C : CoordinateSubspace) {T : RowTheory Gamma ℚ_[2]}
    (H : PrimeLogs.GeometricInput T) (test : T.FixedLine) :
    Selected 2 pair ∧ Selected 3 triple := by
  have hp : Function.Injective originalPair := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [originalPair]
  have hn : ∀ i, originalTriple none ≠ originalPair i := by
    intro i
    fin_cases i
    · simp [originalTriple,originalPair]
    intro he
    have h : (3:ℕ) = 2 :=
      congrArg (fun z => z.1.val) (Sum.inl.inj he)
    contradiction
  have ht : Function.Injective originalTriple := by
    rintro (_|i) (_|j) he
    · rfl
    · exact (hn j he).elim
    · exact (hn i he.symm).elim
    exact congrArg some (hp he)
  constructor
  · apply selected C (by simp) pair_mem
    have he : (fun i => alpha (pair i)) = (fun i => leading (originalPair i)) := by
      funext i
      fin_cases i <;> rfl
    unfold InitialLI
    rw [he]
    exact joint_slopes H test hp
  apply selected C (by simp) triple_mem
  have he : (fun i => alpha (triple i)) = (fun i => leading (originalTriple i)) := by
    funext i
    rcases i with _|i
    · rfl
    fin_cases i <;> rfl
  unfold InitialLI
  rw [he]
  exact joint_slopes H test ht

/-- The two zeta examples also follow directly from the primitive
character comparison, including the difference log 3 minus log 2. -/
theorem zeta_examples (C : CoordinateSubspace) (A : Character.Systems)
    (t : ∀ p s, (A.rows p s).FixedLine) :
    Selected 2 pair ∧ Selected 3 triple := by
  have h := Character.joint A t
  exact ⟨selected C (by simp) pair_mem (pair_initial h),
    selected C (by simp) triple_mem (triple_initial h)⟩

/-- The five-coordinate example, including reduced ordinary
fractions and the binary denominator of rate 14 + 4 log 2. -/
theorem five_selected (C : CoordinateSubspace) (A : Character.Systems)
    (t : ∀ p s, (A.rows p s).FixedLine) (L : Lerch.Canonical.DirectOrdinary) :
    Selected 5 five :=
  selected C (by simp) five_mem (five_initial (Lerch.Canonical.ordinary_direct A t L))

/-- The four-coordinate example of the selection argument. All
geometric inputs concern the actual named entries and coefficient fields.
No separate rational independence or period membership premise is required. -/
theorem four_selected (C : CoordinateSubspace) (A : Character.Systems)
    (t : ∀ p s, (A.rows p s).FixedLine) (L : Lerch.Canonical.DirectOrdinary)
    {G K : Type} [Group G] [Field K]
    (R : MvPolynomial (Fin 1) firstField → RowTheory G K)
    (test : ∀ p, (R p).FixedLine)
    (data : ∀ p, Nonempty (Binary.Test (R p) (fun _ => (double:ℂ)) p))
    (E : EllipticTests) : Selected 4 four :=
  selected C (by simp) four_mem
    (four_initial (Lerch.Canonical.ordinary_direct A t L) R test data E)

end Examples

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
