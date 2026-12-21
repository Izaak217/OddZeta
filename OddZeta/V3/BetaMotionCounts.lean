module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionArray
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Exact rank for selected and complete ordered arrays · v3.0.0

Given independence for the canonical list of Euler entries, the
transcendence degree of any list with all compact entries is the
number of compact entries plus the number of inverse-transpose
orbits met. Choosing any one entry in each orbit gives another
independent list of the same cardinality.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

open Cardinal
open scoped Classical

namespace Recovery

variable {I L : Type} {q : I → ℕ} {J : I → Type} [∀ i, LinearOrder (J i)]
    [Fintype I] [∀ i, Fintype (J i)] {t : ∀ i, J i → ℝ}
    {B : IntermediateField ℚ ℂ} (h : Recovery B q t) (hq : ∀ i, Odd (q i))
    (hi : AlgebraicIndependent B (readValues q t))

include h hq hi

/-- The exact contribution of any pole list, possibly with repetitions. -/
theorem trdeg (b : L → ArrayPole q J) :
    Algebra.trdeg B (generated B (arrayValues t b)) =
      ↑(Nat.card (Address q J) + Nat.card (represented hq b)) := by
  rw [h.field_eq hq b,(independent_iff_trdeg B _).mp (independent_subarray hi _),
    ← Nat.cast_card,Nat.card_sum]

/-- A list taking at most one entry from each orbit is independent. -/
theorem independent [Finite L] (b : L → ArrayPole q J)
    (hb : Function.Injective (orbit hq ∘ b)) :
    AlgebraicIndependent B (arrayValues t b) := by
  apply (independent_iff_trdeg B _).mpr
  rw [h.trdeg hq hi b,← Nat.cast_card,Nat.card_sum,represented,Nat.card_range_of_injective hb]

/-- Repetitions of an orbit are the only losses of independence. -/
theorem independent_iff [Finite L] (b : L → ArrayPole q J) :
    AlgebraicIndependent B (arrayValues t b) ↔ Function.Injective (orbit hq ∘ b) := by
  refine ⟨fun hx => ?_,h.independent hq hi b⟩
  have he := (independent_iff_trdeg B _).mp hx
  rw [h.trdeg hq hi,← Nat.cast_card,Nat.card_sum] at he
  have hc : Nat.card (represented hq b) = Nat.card L :=
    Nat.add_left_cancel (Nat.cast_injective (R := Cardinal) he)
  have hi' : Function.Injective (Set.rangeFactorization (orbit hq ∘ b)) :=
    (Set.rangeFactorization_surjective.bijective_of_nat_card_le hc.ge).1
  exact fun _ _ hxy => hi' (Subtype.ext hxy)

/-- A transversal picks one of the two inverse transposes in every orbit. -/
theorem transversal (b : Kept q J → ArrayPole q J)
    (hb : ∀ a, b a = ordered a ∨ b a = transpose (ordered a)) :
    AlgebraicIndependent B (arrayValues t b) := by
  apply h.independent hq hi b
  have he : orbit hq ∘ b = id := by
    funext a
    rcases hb a with ha | ha
    · exact (congrArg (orbit hq) ha).trans (orbit_ordered hq a)
    · exact (congrArg (orbit hq) ha).trans ((orbit_transpose hq _).trans (orbit_ordered hq a))
  rw [he]
  exact Function.injective_id

/-- Formula (2) for the full ordered array with all its reciprocal entries. -/
theorem full :
    Algebra.trdeg B (generated B (arrayValues t (id : ArrayPole q J → ArrayPole q J))) =
      ↑(∑ i, (q i-1)/2 * ((Fintype.card (J i))^2 + 2 * Fintype.card (J i)) : ℕ) := by
  have he : represented (J := J) hq id = Set.univ :=
    Set.range_eq_univ.mpr (orbit_surjective hq)
  rw [h.trdeg hq hi,he,Nat.card_univ,← Nat.card_sum,Nat.card_eq_fintype_card]
  exact congrArg Nat.cast (card_affine (J := J) hq)

end Recovery
end OddZeta.V3.Beta

#lint+ docBlameThm
