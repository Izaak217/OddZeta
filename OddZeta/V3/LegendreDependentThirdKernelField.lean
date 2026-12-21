module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Dependent third-kind values · v3.0.2

Eliminating a spanning sublist gives exactly the field of the
logarithmic readings on the kernel, with no independence hypothesis.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Forms Forms.Abel Beta
open scoped Classical

namespace Kernel

open Submodule

variable {U V A : Type} [Fintype U] [Fintype V] [Fintype A]
    {B : IntermediateField ℚ ℂ} {M : U → V → ℚ} {y r : U → ℂ} {z : V → ℂ}

/-- The kernel logarithms are already in the field of the selected observations. -/
theorem Model.le (h : Model B M y r z) : generated B (remainder M r) ≤ generated B y := by
  let Y := generated B y
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨a,rfl⟩
  have hy (u) : y u ∈ Y := IntermediateField.subset_adjoin B _ ⟨u,rfl⟩
  have hc : evaluate y a.val - remainder M r a ∈ Y :=
    Y.algebraMap_mem (⟨_,h.cancel a⟩ : B)
  change remainder M r a ∈ Y
  simpa only [sub_sub_cancel] using Y.sub_mem (eval_mem hy a.val) hc

/-- Conversely, a kernel field together with any set of spanning observations
generates all the observations. -/
theorem Model.field (h : Model B M y r z) (t : A → U)
    (hs : span ℚ (Set.range (M ∘ t)) = span ℚ (Set.range M)) :
    generated B y =
      (generated (generated B (remainder M r)) (y ∘ t)).restrictScalars B := by
  let K := generated B (remainder M r)
  let W := generated K (y ∘ t)
  refine le_antisymm (IntermediateField.adjoin_le_iff.mpr ?_) ?_
  · rintro _ ⟨u,rfl⟩
    have hu : M u ∈ span ℚ (Set.range (M ∘ t)) := by
      rw [hs]
      exact subset_span ⟨u,rfl⟩
    obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ℚ).mp hu
    let a : Relations M := ⟨residual t u c,by
      rw [LinearMap.mem_ker,residual_eq]
      exact sub_eq_zero.mpr hc.symm⟩
    have hk : remainder M r a ∈ K := IntermediateField.subset_adjoin B _ ⟨a,rfl⟩
    have hh : evaluate y a.val - remainder M r a ∈ K :=
      K.algebraMap_mem (⟨_,h.cancel a⟩ : B)
    have he : evaluate y a.val ∈ K := by
      simpa only [sub_add_cancel] using K.add_mem hh hk
    have hy : evaluate y a.val ∈ W := W.algebraMap_mem (⟨_,he⟩ : K)
    change evaluate y (residual t u c) ∈ W at hy
    rw [residual_eq] at hy
    have ht (i) : (y ∘ t) i ∈ W := IntermediateField.subset_adjoin K _ ⟨i,rfl⟩
    have ht' : (∑ i, c i • y (t i)) ∈ W := eval_mem ht c
    change y u ∈ W
    simpa only [sub_add_cancel] using W.add_mem hy ht'
  change W ≤ IntermediateField.extendScalars h.le
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  exact IntermediateField.subset_adjoin B _ ⟨t i,rfl⟩

omit [Fintype V] in
/-- The kernel field is contained in any extension carrying all the residuals. -/
theorem remainder_le {L : IntermediateField B ℂ} (M : U → V → ℚ) (hr : ∀ u, r u ∈ L) :
    generated B (remainder M r) ≤ L := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨a,rfl⟩
  exact eval_mem hr a.val

end Kernel

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
