module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchProducts
public import OddZeta.V3.LerchRotationRank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Synthesis from pure product rows and the actual graded symbols · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset Symbols
open scoped Classical


variable {J : Finset Index} {V P W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {D : Places V P} {E : D.Exterior W}
    {A : Selection (matrixOne J (D.diff ∘ D.v))}
    {B : Selection (matrixTwo J D.v E.pair)}

namespace Products

/-- The higher products use the enlarged list of old entries. Each finite part
may require its own previously fixed ladders. Only the relevant test values on
those ladders are required to vanish. -/
def HigherStage (A : Selection (matrixOne J (D.diff ∘ D.v)))
    (B : Selection (matrixTwo J D.v E.pair)) : Prop :=
  let w := selectedWeight A B
  let z := entries J ∘ selected A B
  let old := oldValues w z
  ∀ (s : Finset (Option (Nat.Primes ⊕ Character.Index) ⊕ First w)) (n : ℕ),
    ∃ (other : Higher w → ℂ) (prior : Prior (observedRows D.v (higherIndices A B) other))
      (act : Motion prior (higherValues w z)),
      (∀ r, OldVanishing D r (prior.B r)) ∧
      Checked (joint old s (higherValues w z)) (joint old s ∘ (Subtype.val : act.orbit → _)) n

/-- All row inputs. Rank, orbit surjectivity and denominator identities
are derived below. The two families of fixed-line tests are intrinsic to Checked. -/
def Stages (L : ClassRanks J D E A B) : Prop :=
  FirstStage (firstValues (selectedWeight A B) (entries J ∘ selected A B)) L.firstRow ∧
    HigherStage A B

/-- Higher independence follows from the orbit action, the actual grade ranks
and the finite product comparison over the two-stage coefficient field. -/
theorem HigherStage.independent (H : HigherStage A B) (L : ClassRanks J D E A B) :
    let w := selectedWeight A B
    let z := entries J ∘ selected A B
    AlgebraicIndependent (firstField w z) (higherValues w z) := by
  let w := selectedWeight A B
  let z := entries J ∘ selected A B
  apply Products.independent (oldValues w z) (higher_coefficient w z)
  intro s n
  obtain ⟨other, prior, act, old, ht⟩ := H s n
  refine ⟨act.orbit, Subtype.val, ?_, ht⟩
  intro y
  refine ⟨⟨y, act.full ?_ y⟩, rfl⟩
  intro r
  exact all_higher_free L.exterior A B L.rot L.vanish L.second L.higher other r _
    (old r).1 (old r).2.1 (old r).2.2

/-- Adjoin the first coordinates before the higher ones are tested. -/
theorem Stages.independent {L : ClassRanks J D E A B} (H : Stages L) :
    AlgebraicIndependent comparisonField (entries J ∘ selected A B) :=
  (independent_split (selectedWeight A B) _).mpr
    ⟨H.1.independent L.first_independent, H.2.independent L⟩

/-- The joint benchmark, formula (3) and the full relative polynomial ideal
follow from the pure product rows. -/
theorem Stages.conclusion {L : ClassRanks J D E A B} (H : Stages L)
    (C : Character.Systems) (tc : ∀ p s, (C.rows p s).FixedLine) :
    Conclusion J D E A B := by
  have hi := H.independent
  exact ⟨(joint_iff _).mpr ⟨Character.joint C tc, hi⟩,
    trdeg_entries A B (D.kernel J) (E.kernel J) hi,
    relations_entries A B (D.kernel J) (E.kernel J) hi⟩

end Products

/-- Primitive-damped synthesis with the two local arithmetic inputs and the pure
product presentations. The row data may depend on the finite old coordinates and
the degree bound. -/
theorem synthesis_from_products (C : Character.Systems)
    (tc : ∀ p s, (C.rows p s).FixedLine)
    (X : ExteriorCoordinates E) (T : Rotation.Action J D) (L : Rotation.Local J D)
    (H : Boundary.Inputs J D)
    (rows : Products.Stages ((T.arithmetic L H).toClassRanks X A B)) :
    Conclusion J D E A B :=
  rows.conclusion C tc

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
