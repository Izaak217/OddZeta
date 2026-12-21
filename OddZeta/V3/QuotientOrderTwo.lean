module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientApplications
public import OddZeta.V3.QuotientRepeated
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientOrderTwo · v3.0.0

At order two, a fixed numerator can work at the smaller width
infinitely often, even though that width fails in every short block
of origins under independence.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window

open Polynomial Finset Filter Topology EulerWindow

variable {ι τ F : Type} [Field F] [CharZero F] [Algebra F ℂ]
  {S : Finset ι} {r d : ι → ℕ} {x : ι → ℚ} {s n b h : ℕ}


variable [Fintype τ] {z : τ → ℂ}

/-- The smaller width is realized on an infinite arithmetic sequence
of origins in order two when the harmonic multiplier vanishes. -/
theorem Listed.repeated (l : Listed 2 S r d x z) (g : Regular 2 S r d x)
    (F : Type) [Field F] [CharZero F] [Algebra F ℂ] (A : ℚ[X]) (ha : A.eval 1 = 0) :
    ∃ B : ℚ[X], B.natDegree < (circle ℚ 2 * grid S r d x).natDegree ∧ ∀ m : ℕ,
      Recovers 2 S r d x (A.map (algebraMap ℚ F)) (B.map (algebraMap ℚ F)) z
        (4*m) 1 (Width 2 S r d) := by
  obtain ⟨B,hB,hrec⟩ := repeated_second g.lengths g.nonzero g.total g.original
    g.depth g.disk A ha
  refine ⟨B,hB,fun m => ?_⟩
  obtain ⟨Y,hY,hT⟩ := hrec m
  exact l.recovers F g hY hT le_rfl

/-- The set of successes at the smaller width can thus be infinite.
The field statement about these actual observations is unconditional. -/
theorem Listed.infinite_second (l : Listed 2 S r d x z) (g : Regular 2 S r d x)
    (F : Type) [Field F] [CharZero F] [Algebra F ℂ] (A : ℚ[X]) (ha : A.eval 1 = 0) :
    ∃ B : ℚ[X], B.natDegree < (circle ℚ 2 * grid S r d x).natDegree ∧
      Set.Infinite {p : ℕ × ℕ | Recovers 2 S r d x (A.map (algebraMap ℚ F))
        (B.map (algebraMap ℚ F)) z p.1 p.2 (Width 2 S r d)} := by
  obtain ⟨B,hB,hrec⟩ := l.repeated g F A ha
  refine ⟨B,hB,?_⟩
  have hinj : Function.Injective (fun m : ℕ => ((4*m,1) : ℕ × ℕ)) := by
    intro i j he
    have ht : 4*i = 4*j := congrArg Prod.fst he
    omega
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨m,rfl⟩
  exact hrec m

/-- Even though infinitely many successes at R can occur, every fixed
numerator misses an origin among six tested indices at step one.
This last assertion is conditional on independence of the named list. -/
theorem Listed.second_gap (l : Listed 2 S r d x z) (g : Regular 2 S r d x)
    (hz : AlgebraicIndependent ℚ z) [Algebra.IsAlgebraic ℚ F]
    (A B : F[X]) (a : ℕ) :
    ∃ i : Fin 2, ∃ t : Fin 3,
      ¬Recovers 2 S r d x A B z (a+(4*i.val+t.val)) 1 (Width 2 S r d) :=
  l.block_failure g (hz.extendScalars F) A B a 1


end OddZeta.V3.Quotient.Window

#lint+ docBlameThm
