module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionFreedom
import Mathlib.Tactic.NormNum

/-! # Generating the centre from a spanning family · v3.0.0

A bilinear alternating bracket need only be tested on a spanning
family. The common factor minus two from the sign action is inverted
in the coefficient field.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion


variable {I K X Z : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Z] [Module K Z]

/-- A linear inclusion checked on any family spanning the source. -/
theorem linear_span {x : I → X} (h : Submodule.span K (Set.range x) = ⊤)
    (L : X →ₗ[K] Z) (W : Submodule K Z) (hw : ∀ i, L (x i) ∈ W) (v : X) :
    L v ∈ W := by
  have he : (⊤ : Submodule K X) ≤ W.comap L := by
    rw [← h]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hw i
  exact he Submodule.mem_top

/-- The first displacements specialized at the sign still span. -/
theorem scaled_span [CharZero K] {x : I → X} (h : Submodule.span K (Set.range x) = ⊤) :
    Submodule.span K (Set.range (fun i => (-2 : K) • x i)) = ⊤ := by
  apply top_unique
  rw [← h]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  let V := Submodule.span K (Set.range (fun i => (-2 : K) • x i))
  have hv : (-2 : K) • x i ∈ V := Submodule.subset_span ⟨i,rfl⟩
  have he := V.smul_mem (-2 : K)⁻¹ hv
  rwa [inv_smul_smul₀ (by norm_num : (-2 : K) ≠ 0)] at he

/-- The bracket test on a spanning family suffices to fill the whole central layer. -/
theorem FullBracket.on_span {B : X →ₗ[K] X →ₗ[K] Z} (hb : FullBracket B)
    {x : I → X} (h : Submodule.span K (Set.range x) = ⊤)
    (W : Submodule K Z) (hw : ∀ i j, B (x i) (x j) - B (x j) (x i) ∈ W) : W = ⊤ := by
  let L := B - B.flip
  apply hb
  intro a b
  refine linear_span h (L.flip b) W ?_ a
  intro i
  exact linear_span h (L (x i)) W (hw i) b
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
