module

import Batteries.Tactic.Lint
public import OddZeta.V3.LevelMotionDual
public import OddZeta.V3.LevelMotionPairing
public import OddZeta.V3.LevelMotionSpan

/-! # Marked geometric actions before taking the parity point · v3.0.0

The pairing is equivariant on the original arithmetic action.
The compact and puncture actions are read from the same marked
path, with no assertion of freedom on a Galois kernel.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion

open Module
open Beta (Slot index)

variable {Γ K I : Type} [Group Γ] [Field K]
    {q : I → ℕ} {J : I → Type} [∀ i, LinearOrder (J i)]
    {P : ∀ i, Polarization K (q i)} {p : Γ → First K q J}
    {ρ : ∀ i, Γ →* End K (Plane K (q i))} {τ : Γ →* Kˣ}

/-- Combine a path label and one of its puncture labels. -/
def pole {n : ℕ} {D : Type} [LinearOrder D] (j : D) (k : Punct n j) : Pole n D :=
  ⟨(j,k.val),k.property⟩

/-- Direct sum of compact actions with one copy per marked point. -/
def assemble (J : I → Type) (ρ : ∀ i, Γ →* End K (Plane K (q i))) :
    Γ →* End K (First K q J) where
  toFun g :=
    { toFun := fun y i j => ρ i g (y i j)
      map_add' := by intro u v; funext i j; exact map_add _ _ _
      map_smul' := by intro a u; funext i j; exact map_smul _ a _ }
  map_one' := by
    apply LinearMap.ext
    intro y
    funext i j
    change ρ i 1 (y i j) = y i j
    rw [map_one,one_apply_eq_self]
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro y
    funext i j
    change ρ i (g*h) (y i j) = ρ i g (ρ i h (y i j))
    rw [map_mul,mul_apply_eq_comp]

/-- The marked relative pairing and compact action at all levels. -/
structure Geometry (P : ∀ i, Polarization K (q i)) (ρ : ∀ i, Γ →* End K (Plane K (q i)))
    (τ : Γ →* Kˣ) (p : Γ → First K q J) where
  /-- The chains in the simultaneous compact relative homology. -/
  C : ∀ i, Chains (P i) (ρ i) (fun g => p g i)
  /-- The punctured relative path actions, with chosen boundary coordinate. -/
  row : ∀ i (j : J i), Γ →* (PathRow K (q i) j ≃ₗ[K] PathRow K (q i) j)
  /-- Relative Poincaré pairing, one pole path at a time. -/
  pair : ∀ i (j : J i) (k : Punct (q i) j), Pairing (P i) k
  /-- Forgetting the punctures leaves the chosen compact path action. -/
  path_proj : ∀ g i j y, ((row i j g y).1,(row i j g y).2.1) =
    (y.1,y.1 • p g i j + ρ i g y.2.1)
  /-- Arithmetic equivariance of the pairing against a relative dual
  class written in the simultaneous geometric markings. -/
  equiv : ∀ g i j (k : Punct (q i) j) v w (c : K) u u',
    (C i).act g (c • (C i).dual k.val.1 k.val.2 + (C i).incl u) =
      c • (C i).dual k.val.1 k.val.2 + (C i).incl u' →
    (pair i j k).B (row i j g (0,v,w)).2 (c,u') =
      (τ g : K) * (pair i j k).B (v,w) (c,u)

namespace Geometry

variable (R : Geometry P ρ τ p)

/-- The actual unscaled puncture components of all marked paths. -/
def raw (g : Γ) : Centre K q J := fun i b =>
  (R.row i b.val.1 g (1,0,0)).2.2 ⟨b.val.2,b.property⟩

/-- The normalized readings, including the correction linear in the compact entries. -/
def normalized (g : Γ) : Centre K q J := fun i b =>
  (R.pair i b.val.1 ⟨b.val.2,b.property⟩).read (p g i b.val.1)
    (R.row i b.val.1 g (1,0,0)).2.2

/-- The endpoint path reads its original compact displacement. -/
theorem marked (g : Γ) (i : I) (j : J i) :
    R.row i j g (1,0,0) = (1,p g i j,(R.row i j g (1,0,0)).2.2) := by
  have hp := R.path_proj g i j (1,0,0)
  simp only [one_smul,map_zero,add_zero,Prod.mk.injEq] at hp
  exact Prod.ext hp.1 (Prod.ext hp.2 rfl)

/-- A closed lift projects to the arithmetic action on absolute homology. -/
theorem closed (g : Γ) (i : I) (j : J i)
    (v : Plane K (q i)) (w : Punct (q i) j → K) :
    (R.row i j g (0,v,w)).2 = (ρ i g v,(R.row i j g (0,v,w)).2.2) := by
  have he := R.path_proj g i j (0,v,w)
  simp only [zero_smul,zero_add,Prod.mk.injEq] at he
  exact Prod.ext he.2 rfl

end Geometry
end OddZeta.V3.LevelMotion

#lint+ docBlameThm
