module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticParts

/-! # The actual successive actions of one symplectic bundle · v3.0.0

Raw geometry supplies the three diagonal actions, without choosing
an equivariant splitting of any extension.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Perfect)

variable {Γ K V J : Type} [Group Γ] [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder J] {ρ : Γ →* End K V} {τ : Γ →* Kˣ} {p : Γ → J → V}
    {P : Form K V}

open Bundle

namespace Geometry

variable (G : Geometry P ρ τ p)

/-- The closed-row condition is arithmetically stable. -/
theorem closedPart_stable (s : Γ) {x : Bundle K V J} (hx : x ∈ closedPart K V J) :
    G.bundle s x ∈ closedPart K V J :=
  fun j => (G.boundary s x j).trans (hx j)

/-- The puncture subspace has exactly the common Tate action. -/
theorem puncturePart_action (s : Γ) {x : Bundle K V J} (hx : x ∈ puncturePart K V J) :
    G.bundle s x = (τ s : K) • x := by
  apply Prod.ext
  · rw [G.bundle_first,Prod.smul_fst,hx.2.1,map_zero,smul_zero]
  · funext j
    rw [G.bundle_row,Prod.smul_snd,Pi.smul_apply]
    have he : x.2 j = (0,0,(x.2 j).2.2) := Prod.ext (hx.1 j) (Prod.ext (hx.2.2 j) rfl)
    rw [he]
    exact G.puncture s j _

/-- The defect of the diagonal compact action on a closed row
lies entirely in the puncture layer. -/
theorem compact_defect (s : Γ) {x : Bundle K V J} (hx : x ∈ closedPart K V J) :
    G.bundle s x - middle J (ρ s) x ∈ puncturePart K V J := by
  refine ⟨fun j => ?_,?_,fun j => ?_⟩
  · rw [Prod.snd_sub,Pi.sub_apply,Prod.fst_sub,G.boundary,hx j]
    exact sub_zero _
  · rw [Prod.fst_sub]
    exact sub_self _
  · rw [Prod.snd_sub,Pi.sub_apply,Prod.snd_sub,Prod.fst_sub,G.bundle_row]
    have he := congrArg Prod.snd (G.path_proj s j (x.2 j))
    simp only [hx j,zero_smul,zero_add] at he
    exact sub_eq_zero.mpr he

end Geometry
end OddZeta.V3.Symplectic

#lint+ docBlameThm
