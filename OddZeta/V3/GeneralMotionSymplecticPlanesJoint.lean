module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticPlanesOrbit
public import OddZeta.V3.GeneralMotionSymplecticDerived
public import OddZeta.V3.GeneralMotionSymplecticSupports

/-! # Mixed Tate and complete coefficients with the non-CM row · v3.0.0

The old flag is needed only at one finite extension. All later
tests pass to the intersection, then use a derived term inside
that intersection to fix the old coordinates.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

namespace Planes

open Module Elliptic
open Period (Cyclic OldRow PairClosed Slice table code geometricRow)
open scoped Classical

variable {Γ K I B : Type} [Group Γ] [Field K] {J : I → Type}
    {ρ : Action Γ K I} {c : Γ → Block K J} {H : Subgroup Γ}

variable {r : Γ → B → K}

/-- A row spanning on a derived term inside the chosen subgroup
pairs with every solvable old profile on that subgroup. -/
theorem combine {Y : Type} {v : Γ → Y → K} [Fintype B] [Fintype Y]
    (X : Profile 0 H r) (hr : Cyclic H r) (tr : Period.Transport v)
    (hv : Cyclic (Subgroup.derivedSeries H X.flag.depth) (v ∘ H.subtype)) :
    Cyclic H (fun g (j : B × Y) => r g j.1 * v g j.2) := by
  let L := Subgroup.derivedSeries H X.flag.depth
  have hL : L.map H.subtype ≤ H := by
    rintro _ ⟨s,_,rfl⟩
    exact s.property
  have hv' : Cyclic (L.map H.subtype) v := by
    unfold Cyclic at hv ⊢
    apply top_unique
    rw [← hv]
    apply Submodule.span_mono
    rintro _ ⟨s,rfl⟩
    exact ⟨⟨s.val.val,⟨s.val,s.property,rfl⟩⟩,rfl⟩
  apply Period.cyclic_pair hL hr hv' _ tr
  rintro _ ⟨s,hs,rfl⟩ g hg
  exact X.fixed hs ⟨g,hg⟩

variable [CharZero K] [Fintype I] [∀ i, Fintype (J i)] [∀ i, LinearOrder (J i)]
    {z : Γ → Centre K J}

/-- On every test subgroup there is a common arithmetic restriction
on which the non-CM table spans over the prior coefficient profile. -/
theorem joint [Fintype B] (old : Covered 0 r)
    (hr : ∀ H : Subgroup Γ, H.index ≠ 0 → Cyclic H r)
    (hc : Crossed ρ c) (hz : Lifted ρ c z)
    (ho : OpenImage ρ) (hi : KummerIndependent ρ c)
    (hR : ∀ H : Subgroup Γ, H.index ≠ 0 → OpenImage (restrict ρ H))
    (n : ℕ) (tr : Period.Transport (geometricRow ρ c z n))
    (H : Subgroup Γ) (hH : H.index ≠ 0) :
    Cyclic H (fun g (j : B × Slice I (Period.Affine J) n) =>
      r g j.1 * geometricRow ρ c z n g j.2) := by
  obtain ⟨L,hL,hf,⟨X⟩⟩ := old.common H hH
  exact cyclic_up hL (combine X (hr L hf) tr (restricted_cyclic hc hz ho hi hf (hR L hf) _ n))

end Planes
end OddZeta.V3.Symplectic

#lint+ docBlameThm
