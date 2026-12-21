module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchProductTests
public import OddZeta.V3.LerchOrdinarySelection

/-! # Exact joint criterion on the original primitive-damped family · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset
open scoped Classical

variable {J : Finset Index}
  {V W : Type} [AddCommGroup V] [Module AlgNumbers V]
  [AddCommGroup W] [Module AlgNumbers W]
  {M₁ : lowPart J 1 → V} {M₂ : lowPart J 2 → W}

/-- When every input position was selected, the original family of columns
is independent. This includes the empty family. -/
theorem Selection.independent_of_surjective {I : Type} {M : I → V}
    (A : Selection M) (h : Function.Surjective A.pick) : LinearIndependent AlgNumbers M := by
  obtain ⟨f, hf⟩ := Function.surjective_iff_hasRightInverse.mp h
  have he : (M ∘ A.pick) ∘ f = M := funext fun i => congrArg M (hf i)
  rw [← he]
  exact A.independent.comp f hf.injective

/-- The selected labels exhaust the input precisely when there is no cubic
exception and both low-weight column families are independent. -/
theorem selected_surjective_iff (A : Selection M₁) (B : Selection M₂) :
    Function.Surjective (selected A B) ↔ (∀ i ∈ J, ¬i.Cubic) ∧
      LinearIndependent AlgNumbers M₁ ∧ LinearIndependent AlgNumbers M₂ := by
  have hr (s : regularPart J) : s.val.Regular := (mem_filter.mp s.property).2
  have h1 (s : lowPart J 1) : s.val.Low 1 := (mem_filter.mp s.property).2
  have h2 (s : lowPart J 2) : s.val.Low 2 := (mem_filter.mp s.property).2
  constructor
  · intro hs
    refine ⟨?_, A.independent_of_surjective ?_, B.independent_of_surjective ?_⟩
    · intro i hi hc
      obtain ⟨s | s | s, he⟩ := hs ⟨i, hi⟩
      · have hv : s.val = i := congrArg (fun a : J => a.val) he
        exact (hr s).2.2 (hv.symm ▸ hc)
      · have hv : (A.pick s).val.k = i.k := congrArg (fun a : J => a.val.k) he
        have hk := (h1 (A.pick s)).2
        have hk' := hc.2.1
        omega
      · have hv : (B.pick s).val.k = i.k := congrArg (fun a : J => a.val.k) he
        have hk := (h2 (B.pick s)).2
        have hk' := hc.2.1
        omega
    · intro i
      obtain ⟨s | s | s, he⟩ := hs (original (J := J) (P := fun i => i.Low 1) i)
      · have hv : s.val = i.val := congrArg (fun a : J => a.val) he
        exact ((hr s).1 (hv.symm ▸ h1 i)).elim
      · exact ⟨s, Subtype.ext (congrArg (fun a : J => a.val) he)⟩
      · have hv : (B.pick s).val.k = i.val.k := congrArg (fun a : J => a.val.k) he
        have hk := (h2 (B.pick s)).2
        have hk' := (h1 i).2
        omega
    · intro i
      obtain ⟨s | s | s, he⟩ := hs (original (J := J) (P := fun i => i.Low 2) i)
      · have hv : s.val = i.val := congrArg (fun a : J => a.val) he
        exact ((hr s).2.1 (hv.symm ▸ h2 i)).elim
      · have hv : (A.pick s).val.k = i.val.k := congrArg (fun a : J => a.val.k) he
        have hk := (h1 (A.pick s)).2
        have hk' := (h2 i).2
        omega
      · exact ⟨s, Subtype.ext (congrArg (fun a : J => a.val) he)⟩
  · rintro ⟨hc, ha, hb⟩ i
    rcases i.val.cases with h | h | h | h
    · exact ⟨.inl ⟨i.val, mem_filter.mpr ⟨i.property, h⟩⟩, rfl⟩
    · let j : lowPart J 1 := ⟨i.val, mem_filter.mpr ⟨i.property, h⟩⟩
      obtain ⟨a, he⟩ := A.surjective ha j
      refine ⟨.inr (.inl a), Subtype.ext ?_⟩
      change (A.pick a).val = i.val
      rw [he]
    · let j : lowPart J 2 := ⟨i.val, mem_filter.mpr ⟨i.property, h⟩⟩
      obtain ⟨b, he⟩ := B.surjective hb j
      refine ⟨.inr (.inr b), Subtype.ext ?_⟩
      change (B.pick b).val = i.val
      rw [he]
    · exact (hc i.val i.property h).elim

/-- Joint independence of the original list implies the two column conditions
using only the upper-bound kernel comparisons. No fixed-line test is used here. -/
theorem joint_necessary (A : Selection M₁) (B : Selection M₂)
    (h₁ : KernelLands M₁ (entries (lowPart J 1)))
    (h₂ : KernelLands M₂ (entries (lowPart J 2)))
    (h : AlgebraicIndependent AlgNumbers (Sum.elim (entries J) Character.values)) :
    (∀ i ∈ J, ¬i.Cubic) ∧ LinearIndependent AlgNumbers M₁ ∧ LinearIndependent AlgNumbers M₂ := by
  have hi := ((joint_iff _).mp h).2
  have hsel := hi.comp (selected A B) (selected_injective A B)
  have hc := adjoin_entries A B h₁ h₂
  have ht := trdeg_adjoin_independent hi
  rw [hc, trdeg_adjoin_independent hsel, Cardinal.mk_fintype, Cardinal.mk_fintype] at ht
  have he := Nat.cast_injective ht
  exact (selected_surjective_iff A B).mp
    (((Fintype.bijective_iff_injective_and_card _).mpr ⟨selected_injective A B, he⟩).2)

section Concrete

variable {X P Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {D : Places X P} {E : D.Exterior Y}
  {A : Selection (matrixOne J (D.diff ∘ D.v))}
  {B : Selection (matrixTwo J D.v E.pair)}

/-- The equivalence for the actual finite list, with the complete benchmark
retained on both the necessary and the sufficient sides. -/
theorem Conclusion.joint_criterion (H : Conclusion J D E A B) :
    AlgebraicIndependent AlgNumbers (Sum.elim (entries J) Character.values) ↔
      (∀ i ∈ J, ¬i.Cubic) ∧
      LinearIndependent AlgNumbers (matrixOne J (D.diff ∘ D.v)) ∧
      LinearIndependent AlgNumbers (matrixTwo J D.v E.pair) := by
  refine ⟨joint_necessary A B (D.kernel J) (E.kernel J), fun hc => ?_⟩
  have hi := (joint_iff _).mp H.joint
  obtain ⟨f, hf⟩ := Function.surjective_iff_hasRightInverse.mp ((selected_surjective_iff A B).mpr hc)
  have he : (entries J ∘ selected A B) ∘ f = entries J :=
    funext fun i => congrArg (entries J) (hf i)
  exact (joint_iff _).mpr ⟨hi.1, he ▸ hi.2.comp f hf.injective⟩

/-- Main criterion assembled from the arithmetic data and the two stages of
the product presentations. The exceptional entry is exactly p = 2, k = 3,
a = 1 and conductor one. -/
theorem joint_criterion (C : Character.Systems) (tc : ∀ p s, (C.rows p s).FixedLine)
    (Z : ExteriorCoordinates E) (T : Rotation.Action J D) (L : Rotation.Local J D)
    (H : Boundary.Inputs J D)
    (rows : Products.Stages ((T.arithmetic L H).toClassRanks Z A B)) :
    AlgebraicIndependent AlgNumbers (Sum.elim (entries J) Character.values) ↔
      (∀ i ∈ J, ¬i.Cubic) ∧
      LinearIndependent AlgNumbers (matrixOne J (D.diff ∘ D.v)) ∧
      LinearIndependent AlgNumbers (matrixTwo J D.v E.pair) :=
  (synthesis_from_products C tc Z T L H rows).joint_criterion

end Concrete


end OddZeta.V3.Lerch
end

#lint+ docBlameThm
