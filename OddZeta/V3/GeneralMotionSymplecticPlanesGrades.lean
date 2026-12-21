module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticPlanesRaw

/-! # The consecutive grades of one elliptic factor · v3.0.0

Repeated copies of the same plane occur in the middle grade.
Both other grades retain their original commuting actions.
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

open _root_.OddZeta.V3.Symplectic.Bundle

variable [∀ i, LinearOrder (J i)] {d : Γ → Block K J} (R : Relative ρ c d)

/-- Every pure puncture in a single curve bundle transforms by
the same Tate scalar, independently of the pole labels. -/
theorem scalar (i : I) (s : Γ) {x : Bundle K (V K) (J i)}
    (hx : x ∈ puncturePart K (V K) (J i)) : part R i s x = R.tate s • x := by
  apply Prod.ext
  · rw [first,Prod.smul_fst,hx.2.1,map_zero,smul_zero]
  · funext j
    rw [path,Prod.smul_snd,Pi.smul_apply]
    have he : x.2 j = (0,0,(x.2 j).2.2) := Prod.ext (hx.1 j) (Prod.ext (hx.2.2 j) rfl)
    rw [he]
    exact puncture R i s j _

/-- After retaining only closed paths, the defect of the repeated
absolute action is a puncture. -/
theorem compact_defect (i : I) (s : Γ) {x : Bundle K (V K) (J i)}
    (hx : x ∈ closedPart K (V K) (J i)) :
    part R i s x - middle (J i) (compact ρ i s) x ∈ puncturePart K (V K) (J i) := by
  refine ⟨fun j => ?_,?_,fun j => ?_⟩
  · rw [Prod.snd_sub,Pi.sub_apply,Prod.fst_sub,boundary,hx j]
    exact sub_zero _
  · rw [Prod.fst_sub]
    exact sub_self _
  · rw [Prod.snd_sub,Pi.sub_apply,Prod.snd_sub,Prod.fst_sub,path]
    have he := congrArg Prod.snd (R.path_proj s i j (x.2 j))
    simp only [hx j,zero_smul,zero_add] at he
    exact sub_eq_zero.mpr he

/-- Stability of the three terms on each individual curve. -/
theorem stable (i : I) (s : Γ) (n : ℕ) (x : Bundle K (V K) (J i))
    (hx : x ∈ levels K (V K) (J i) n) : part R i s x ∈ levels K (V K) (J i) n := by
  match n with
  | 0 => exact Submodule.mem_top
  | 1 => exact fun j => (boundary R i s x j).trans (hx j)
  | 2 =>
    rw [scalar R i s hx]
    exact (levels K (V K) (J i) 2).smul_mem _ hx
  | _+3 =>
    change x = 0 at hx
    rw [hx,map_zero]
    exact Submodule.zero_mem _

end Planes
end OddZeta.V3.Symplectic

#lint+ docBlameThm
