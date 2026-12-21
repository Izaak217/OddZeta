module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticGeometry

/-! # Raw compact and relative action for the next genus · v3.0.0

Keep one copy of compact homology even for an empty list of marked
points. Each punctured row carries its prescribed boundary, compact
and Tate grades. The latter action follows from the actual pairing.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module

variable {Γ K V J : Type} [Group Γ] [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder J] {ρ : Γ →* End K V} {τ : Γ →* Kˣ} {p : Γ → J → V}
    {P : Form K V}

/-- The compact representation together with all marked open paths. -/
abbrev Bundle (K V J : Type) [LinearOrder J] := V × (∀ j : J, PathRow K V j)

namespace Geometry

variable (G : Geometry P ρ τ p)

/-- The direct sum of the compact and punctured arithmetic actions. -/
def bundle : Γ →* End K (Bundle K V J) where
  toFun g :=
    { toFun := fun z => (ρ g z.1,fun j => G.row j g (z.2 j))
      map_add' := fun v w => by
        refine Prod.ext (map_add (ρ g) _ _) (funext fun j => map_add (G.row j g) _ _)
      map_smul' := fun a v => by
        refine Prod.ext (map_smul (ρ g) _ _) (funext fun j => map_smul (G.row j g) _ _) }
  map_one' := by
    apply LinearMap.ext
    intro z
    change (ρ 1 z.1,fun j => G.row j 1 (z.2 j)) = z
    simp only [map_one,one_apply_eq_self]
  map_mul' s t := by
    apply LinearMap.ext
    intro z
    change (ρ (s*t) z.1,fun j => G.row j (s*t) (z.2 j)) =
      (ρ s (ρ t z.1),fun j => G.row j s (G.row j t (z.2 j)))
    simp only [map_mul,mul_apply_eq_comp]

/-- The compact component of the bundle is the absolute action. -/
theorem bundle_first (s : Γ) (x : Bundle K V J) :
    (G.bundle s x).1 = ρ s x.1 := rfl

/-- The jth path component is exactly the given punctured path action. -/
theorem bundle_row (s : Γ) (x : Bundle K V J) (j : J) :
    (G.bundle s x).2 j = G.row j s (x.2 j) := rfl

/-- Boundary coordinates of the path action are fixed. -/
theorem boundary (s : Γ) (x : Bundle K V J) (j : J) :
    ((G.bundle s x).2 j).1 = (x.2 j).1 := by
  have he := congrArg Prod.fst (G.path_proj s j (x.2 j))
  exact he

/-- Every pure puncture has the same Tate action, without any
choice of equivariant lift for the relative paths. -/
theorem puncture (s : Γ) (j : J) (w : Punct j → K) :
    G.row j s (0,0,w) = (τ s:K) • ((0,0,w) : PathRow K V j) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [Prod.smul_fst,smul_zero]
    exact congrArg Prod.fst (G.path_proj s j (0,0,w))
  · have h := congrArg Prod.fst (G.closed s j 0 w)
    simpa only [Prod.smul_snd,Prod.smul_fst,smul_zero,map_zero] using h
  · funext k
    have h := G.closed_shift s j k 0 w
    simp only [Pairing.read,map_zero,add_zero] at h
    rw [mul_left_comm (τ s:K)] at h
    exact mul_left_cancel₀ (G.pair j k).normalizer_ne h

end Geometry
end OddZeta.V3.Symplectic

#lint+ docBlameThm
