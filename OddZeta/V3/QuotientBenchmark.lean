module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientConductors
public import OddZeta.V3.LerchDegree
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientBenchmark · v3.0.0

Transfer independence from the full primitive-character benchmark and
one interior list to the finite list actually recovered by the quotient.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window

open Polynomial Finset Filter Topology EulerWindow

variable {ι τ F : Type} [Field F] [CharZero F] [Algebra F ℂ]
  {S : Finset ι} {r d : ι → ℕ} {x : ι → ℚ} {s n b h : ℕ}



/-- Interleave a family of interior indices with the selected circular entries. -/
def benchmarkIndex (s : ℕ) (f : Interior S r d → τ) : Index s S r d → τ ⊕ Benchmark
  | none => .inr (circleIndex 0)
  | some (.inl k) => .inr (circleIndex (k.val + 1))
  | some (.inr j) => .inl (f j)

/-- The interleaving never duplicates any selected index. -/
theorem benchmarkIndex_injective {f : Interior S r d → τ} (hf : Function.Injective f) :
    Function.Injective (benchmarkIndex s f) := by
  rintro (_|k) (_|l)
  · exact fun _ => rfl
  · rcases l with l|l <;> simp [benchmarkIndex, circleIndex_injective.eq_iff]
  · rcases k with k|k <;> simp [benchmarkIndex, circleIndex_injective.eq_iff]
  rcases k with k|k <;> rcases l with l|l <;>
    simp [benchmarkIndex, circleIndex_injective.eq_iff, hf.eq_iff, Fin.val_inj]

/-- An injectively selected subfamily of a joint comparison theorem
gives independence of the exact circular and interior shift list. -/
theorem shiftList_independent {f : Interior S r d → τ} {g : τ → ℂ}
    (hf : Function.Injective f)
    (hg : ∀ i, g (f i) = shiftList s S r d x (some (.inr i)))
    (hz : AlgebraicIndependent AlgNumbers (Sum.elim g Character.values)) :
    AlgebraicIndependent ℚ (shiftList s S r d x) := by
  have he : shiftList s S r d x = Sum.elim g Character.values ∘ benchmarkIndex s f := by
    funext a
    rcases a with _|k
    · exact circleIndex_pi.symm
    rcases k with k|j
    · exact (circleIndex_value _ k.val.succ_pos).symm
    exact (hg j).symm
  rw [he]
  exact (hz.comp _ (benchmarkIndex_injective hf)).restrictScalars
    (algebraMap ℚ AlgNumbers).injective

/-- The corresponding subfamily principle for unscaled polylogarithms. -/
theorem pointList_independent {I : Finset ℚ} {d : ℚ → ℕ}
    {f : Interior I (fun _ => 1) d → τ} {g : τ → ℂ}
    (hf : Function.Injective f)
    (hg : ∀ i, g (f i) = pointList s I d (some (.inr i)))
    (hz : AlgebraicIndependent AlgNumbers (Sum.elim g Character.values)) :
    AlgebraicIndependent ℚ (pointList s I d) := by
  have he : pointList s I d = Sum.elim g Character.values ∘ benchmarkIndex s f := by
    funext a
    rcases a with _|k
    · exact circleIndex_pi.symm
    rcases k with k|j
    · exact (circleIndex_value _ k.val.succ_pos).symm
    exact (hg j).symm
  rw [he]
  exact (hz.comp _ (benchmarkIndex_injective hf)).restrictScalars
    (algebraMap ℚ AlgNumbers).injective

/-- For any rational grid it suffices to prove independence of its
interior entries over the full comparison field, and the character theorem. -/
theorem shiftList_of_comparison
    (hc : AlgebraicIndependent AlgNumbers Character.values)
    (hi : AlgebraicIndependent Lerch.comparisonField
      (fun i => shiftList s S r d x (some (.inr i)))) :
    AlgebraicIndependent ℚ (shiftList s S r d x) :=
  shiftList_independent Function.injective_id (fun _ => rfl)
    ((Lerch.joint_iff _).mpr ⟨hc, hi⟩)

/-- The same sufficient hypotheses for a set of rational points. -/
theorem pointList_of_comparison {I : Finset ℚ} {d : ℚ → ℕ}
    (hc : AlgebraicIndependent AlgNumbers Character.values)
    (hi : AlgebraicIndependent Lerch.comparisonField
      (fun i => pointList s I d (some (.inr i)))) :
    AlgebraicIndependent ℚ (pointList s I d) :=
  pointList_independent Function.injective_id (fun _ => rfl)
    ((Lerch.joint_iff _).mpr ⟨hc, hi⟩)


end OddZeta.V3.Quotient.Window

#lint+ docBlameThm
