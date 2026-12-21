module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticReduction

/-! # Extension of the rational relation space · v3.0.0

Base extension of the kernel is proved on the word coordinates.
Subtract the lift of the projection of every coordinate vector.
Those differences are rational relations and generate the full
extended kernel.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open scoped Classical

variable {D V₀ C : Type} [Fintype D] [AddCommGroup V₀] [Module ℚ V₀]
    {degree : D → ℕ} {R : Words ℚ V₀ degree} {S₀ : Set (End ℚ V₀)}
    (E : Frame R S₀ C) (K : Type) [Field K] [CharZero K]

namespace Words

/-- The base change of the rational relation space inside the ambient word space. -/
def baseRelations (R : Words ℚ V₀ degree) (S₀ : Set (End ℚ V₀)) (K : Type)
    [Field K] [CharZero K] : Submodule K (D → K) :=
  Submodule.span K (Set.range fun z : R.relations S₀ => rationalColumn K z.val)

end Words

namespace Frame

/-- Original relations are killed by the extended projection. -/
theorem kills (z : D → ℚ) (hz : z ∈ R.relations S₀) :
    E.projectK K (rationalColumn K z) = 0 := by
  have he : (R.relations S₀).mkQ z = 0 := by
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact hz
  funext i
  rw [E.projectK_cast,he,map_zero,Finsupp.zero_apply,Rat.cast_zero,Pi.zero_apply]

variable [Fintype C]

/-- The difference for each individual word is an extended rational relation. -/
theorem single_relation (d : D) :
    Pi.single d 1 - E.liftK K (rationalColumn K (E.project d)) ∈ R.baseRelations S₀ K := by
  apply Submodule.subset_span
  refine ⟨⟨_,E.relation d⟩,?_⟩
  funext j
  simp [E.liftK_apply,Finset.sum_apply,rationalColumn_apply,Pi.single_apply,apply_ite,
    Rat.cast_sum]

/-- Subtraction of the lifted projection always lands in the extended kernel. -/
theorem difference (z : D → K) : z - E.liftK K (E.projectK K z) ∈ R.baseRelations S₀ K := by
  have he : z - E.liftK K (E.projectK K z) =
      ∑ d, z d • (Pi.single d 1 - E.liftK K (rationalColumn K (E.project d))) := by
    rw [E.projectK_apply,map_sum]
    simp only [smul_sub,← Pi.single_smul,smul_eq_mul,mul_one,Finset.sum_sub_distrib,
      Finset.univ_sum_single,map_smul]
  rw [he]
  exact (R.baseRelations S₀ K).sum_mem
    (fun d _ => (R.baseRelations S₀ K).smul_mem _ (E.single_relation K d))

/-- The kernel in the comparison field is exactly the span of the original
relations, with no extra rationality assumptions on the scalar extension. -/
theorem ker_projectK : LinearMap.ker (E.projectK K) = R.baseRelations S₀ K := by
  apply le_antisymm
  · intro z hz
    have he := E.difference K z
    rwa [LinearMap.mem_ker.mp hz,map_zero,sub_zero] at he
  · apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    exact E.kills K z.val z.property

end Frame
end OddZeta.V3.Symplectic

#lint+ docBlameThm
