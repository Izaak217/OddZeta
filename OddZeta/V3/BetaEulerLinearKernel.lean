module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerLinearLaws
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerLinearKernel · v3.0.0

The complete linear relation space of the full ordered array
modulo constants.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion

open Beta Beta.Euler Finset

variable {n : ℕ} {D : Type} [LinearOrder D]
variable {R W : Type*} [Field R] [CharZero R] [AddCommGroup W] [Module R W]


variable {ι : Type} {q : ι → ℕ} {J : ι → Type} [∀ i, LinearOrder (J i)]
    {t : ∀ i, J i → ℝ} {B : IntermediateField ℚ ℂ}

open Finsupp

/-- A coordinate as a formal linear expression. -/
def atom (B : IntermediateField ℚ ℂ) (u : Sheet q J) : Sheet q J →₀ B :=
  Finsupp.single u 1

/-- Linear span of the middle-column vectors and the odd-rotation sums. -/
def lawSpace (B : IntermediateField ℚ ℂ) (q : ι → ℕ) (J : ι → Type) :
    Submodule B (Sheet q J →₀ B) :=
  Submodule.span B {z | LinearLaw (atom B) z}

omit [∀ i, LinearOrder (J i)] in
/-- These formal relations vanish upon evaluation modulo constants. -/
theorem lawSpace_le (H : Ground B q t) :
    lawSpace B q J ≤ LinearMap.ker (linearCombination B (coset B ∘ readAll q t)) := by
  rw [lawSpace,Submodule.span_le]
  intro z hz
  change LinearLaw (atom B) z at hz
  rw [SetLike.mem_coe,LinearMap.mem_ker]
  cases hz with
  | middle i j a ha =>
    rw [firstAt,atom,linearCombination_single,one_smul]
    exact linear_law_zero H (.middle i j a ha)
  | oddSum i j l he =>
    simp only [map_sum,poleAt,atom,linearCombination_single,one_smul]
    exact linear_law_zero H (.oddSum i j l he)

omit [∀ i, LinearOrder (J i)] in
/-- Every formal linear expression splits into selected coordinates
and a sum of the known laws. -/
theorem decompose (B : IntermediateField ℚ ℂ) (q : ι → ℕ) (J : ι → Type) :
    LinearMap.range (Finsupp.lmapDomain B B (select q J)) ⊔ lawSpace B q J = ⊤ := by
  apply top_unique
  rw [← (Finsupp.basisSingleOne (ι := Sheet q J) (R := B)).span_eq,Submodule.span_le]
  rintro _ ⟨u,rfl⟩
  refine linear_recover (x := atom B) ?_ ?_ u
  · intro v
    apply Submodule.mem_sup_left
    exact ⟨Finsupp.single v 1,by rw [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]; rfl⟩
  intro z hz
  exact Submodule.mem_sup_right (Submodule.subset_span hz)

/-- Exact linear relation space of the ordered sheet modulo constants.
No additional diagonal or degree-four relation is needed. -/
theorem linear_kernel [Fintype ι] [∀ i, Fintype (J i)]
    (H : Ground B q t) (h : AlgebraicIndependent B (readValues q t)) :
    LinearMap.ker (linearCombination B (coset B ∘ readAll q t)) = lawSpace B q J := by
  apply le_antisymm _ (lawSpace_le H)
  intro z hz
  have hm : z ∈ LinearMap.range (Finsupp.lmapDomain B B (select q J)) ⊔ lawSpace B q J :=
    by rw [decompose]; exact Submodule.mem_top
  obtain ⟨_,⟨c,rfl⟩,v,hv,rfl⟩ := Submodule.mem_sup.mp hm
  have hv' := LinearMap.mem_ker.mp (lawSpace_le H hv)
  rw [LinearMap.mem_ker,map_add,hv',add_zero,Finsupp.lmapDomain_apply,
    Finsupp.linearCombination_mapDomain] at hz
  have hi := linearIndependent_iff_injective_finsuppLinearCombination.mp
    (linear_selection_independent H h)
  have hc : c = 0 := hi (hz.trans (map_zero _).symm)
  rwa [hc,map_zero,zero_add]


end OddZeta.V3.LevelMotion

#lint+ docBlameThm
