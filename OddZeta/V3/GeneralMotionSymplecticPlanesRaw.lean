module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticPlanesArea

/-! # Compact and open paths on each non-CM curve · v3.0.0

The marked cocycle and duality form determine each puncture
action. This is the same relative model that supplies the finite
elliptic comparison.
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

/-- All relative paths on one curve together with one independent
copy of its absolute homology. -/
def part (i : I) : Γ →* End K (Bundle K (V K) (J i)) where
  toFun g :=
    { toFun := fun x => (ρ i g x.1,fun j => R.row i j g (x.2 j))
      map_add' := fun x y =>
        Prod.ext (map_add (ρ i g) _ _) (funext fun j => map_add (R.row i j g) _ _)
      map_smul' := fun a x =>
        Prod.ext (map_smul (ρ i g) a _) (funext fun j => map_smul (R.row i j g) a _) }
  map_one' := by
    apply LinearMap.ext
    intro x
    change (ρ i 1 x.1,fun j => R.row i j 1 (x.2 j)) = x
    simp only [map_one,one_apply_eq_self]
  map_mul' s t := by
    apply LinearMap.ext
    intro x
    change (ρ i (s*t) x.1,fun j => R.row i j (s*t) (x.2 j)) =
      (ρ i s (ρ i t x.1),fun j => R.row i j s (R.row i j t (x.2 j)))
    simp only [map_mul,mul_apply_eq_comp]

/-- Compact projection on the marked copy. -/
theorem first (i : I) (s : Γ) (x : Bundle K (V K) (J i)) :
    (part R i s x).1 = ρ i s x.1 := rfl

/-- Path projection on the indicated direct summand. -/
theorem path (i : I) (s : Γ) (x : Bundle K (V K) (J i)) (j : J i) :
    (part R i s x).2 j = R.row i j s (x.2 j) := rfl

/-- Every path boundary is fixed before passing to a quotient. -/
theorem boundary (i : I) (s : Γ) (x : Bundle K (V K) (J i)) (j : J i) :
    ((part R i s x).2 j).1 = (x.2 j).1 := by
  have hp := congrArg Prod.fst (R.path_proj s i j (x.2 j))
  exact hp

/-- On the puncture directions the actual pairing forces one
common Tate character, including nondiagonal relative rows. -/
theorem puncture (i : I) (s : Γ) (j : J i) (w : Punct j → K) :
    R.row i j s (0,0,w) = R.tate s • ((0,0,w) : PathRow K (V K) j) := by
  have hc : (R.row i j s (0,0,w)).2.1 = 0 :=
    (R.compact s i j 0 w).trans (map_zero _)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [Prod.smul_fst,smul_zero]
    exact congrArg Prod.fst (R.path_proj s i j (0,0,w))
  · rw [Prod.smul_snd,Prod.smul_fst,smul_zero]
    exact hc
  · funext k
    have he := R.equiv s i j k 0 w (1,0)
    have hf : (R.row i j s (0,0,w)).2 = (0,(R.row i j s (0,0,w)).2.2) := Prod.ext hc rfl
    rw [hf,R.pole_proj,one_smul,map_zero,add_zero,
      (R.pair i j k).change_pairing 0 _ w,(R.pair i j k).puncture] at he
    simp only [Period.area,Prod.fst_zero,Prod.snd_zero,mul_zero,zero_mul,sub_zero,add_zero,mul_sub,add_sub_cancel] at he
    rw [mul_left_comm] at he
    exact mul_left_cancel₀ (R.pair i j k).hβ he

end Planes
end OddZeta.V3.Symplectic

#lint+ docBlameThm
