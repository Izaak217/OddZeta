module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticKernel
public import OddZeta.V3.GeneralMotionSymplecticSpread

/-! # Kernel comparison of the compact word quotient · v3.0.0

A dense extended locus over the rational compact group tests every
rational relation. Conversely, one simultaneous nonzero scale of the
compact group already detects all new coefficients.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open scoped Classical

variable {D V₀ C : Type} [Fintype D] [AddCommGroup V₀] [Module ℚ V₀]
    {degree : D → ℕ} {R : Words ℚ V₀ degree} {S₀ : Set (End ℚ V₀)}
    (E : Frame R S₀ C) {K : Type} [Field K] [CharZero K]

variable {V : Type} [AddCommGroup V] [Module K V] {W : Words K V degree}
    {Ω S : Set (End K V)}

/-- Vanishing on the rational compact group extends to all matrices in
the chosen locus and all base changes of the rational relations. -/
theorem Spread.subset (P : Spread R S₀ W Ω) : R.baseRelations S₀ K ≤ W.relations Ω := by
  apply Submodule.span_le.mpr
  rintro _ ⟨z,rfl⟩
  exact (W.mem_relations _ _).mpr (fun m hm => P.vanish _ z.property m hm)

namespace Frame

variable [Fintype C]

/-- The row on extended columns agrees with the projection and the reduced row. -/
theorem read_project (P : Spread R S₀ W Ω) (m : End K V) (hm : m ∈ Ω) (z : D → K) :
    W.value m z = ∑ i, E.projectK K z i * E.reduced W m i := by
  have hz := P.subset (E.difference K z)
  have he := (W.mem_relations Ω _).mp hz m hm
  rw [map_sub,sub_eq_zero,E.liftK_apply,map_sum] at he
  simp only [map_smul,smul_eq_mul] at he
  exact he

/-- The comparison has exactly the scalar-extended rational kernel whenever
its testing locus contains one common nonzero multiple of the full compact group. -/
theorem compare_kernel (P : Spread R S₀ W Ω) (inc : Contains R S₀ W S)
    (neg : ∀ m ∈ S, -m ∈ S) {a : K} (ha : a ≠ 0) (inΩ : ∀ m ∈ S, a • m ∈ Ω) :
    W.relations Ω = LinearMap.ker (E.projectK K) := by
  apply le_antisymm
  · intro z hz
    apply LinearMap.mem_ker.mpr
    funext i
    apply (Period.total_iff _).mp (E.scaled_total W inc neg ha) (E.projectK K z) _ i
    intro m
    rw [← E.read_project P _ (inΩ _ m.property)]
    exact (W.mem_relations Ω _).mp hz _ (inΩ _ m.property)
  · rw [E.ker_projectK]
    exact P.subset

end Frame
end OddZeta.V3.Symplectic

#lint+ docBlameThm
