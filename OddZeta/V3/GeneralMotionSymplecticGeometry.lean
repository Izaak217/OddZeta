module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticPairing
public import OddZeta.V3.GeneralMotionSymplecticChains

/-! # Relative markings for symplectic period rows · v3.0.0

Equivariance is imposed only for the actual Poincaré pairing of
closed cycles against the marked dual classes. Its first slots are
the fixed-boundary endpoint readings. There is no assumption on
the span of their arithmetic images.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module

variable {Γ K V J : Type} [Group Γ] [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder J] {ρ : Γ →* End K V} {τ : Γ →* Kˣ} {p : Γ → J → V}

/-- The geometric data used in the proof over each finite extension. -/
structure Geometry (P : Form K V) (ρ : Γ →* End K V)
    (τ : Γ →* Kˣ) (p : Γ → J → V) where
  /-- Compact relative chains on the family of endpoints. -/
  C : Chains ρ p
  /-- The marked arithmetic action on the punctured path to j. -/
  row : ∀ j : J, Γ →* (PathRow K V j ≃ₗ[K] PathRow K V j)
  /-- Pairing with the chosen dual relative path. -/
  pair : ∀ (j : J) (k : Punct j), Pairing P k
  /-- The quotient forgetting punctures has the prescribed marked action. -/
  path_proj : ∀ g j y, ((row j g y).1,(row j g y).2.1) =
    (y.1,y.1 • p g j + ρ g y.2.1)
  /-- Arithmetic equivariance with values in the Tate line. -/
  equiv : ∀ g j (k : Punct j) v w (c : K) u u',
    C.act g (c • C.dual k.val + C.incl u) = c • C.dual k.val + C.incl u' →
    (pair j k).B (row j g (0,v,w)).2 (c,u') = (τ g : K) * (pair j k).B (v,w) (c,u)

namespace Geometry

variable {P : Form K V} (G : Geometry P ρ τ p)

/-- Actual puncture readings of the moved paths at the boundary vector. -/
def raw (g : Γ) (b : Pole J) : K :=
  (G.row b.val.1 g (1,0,0)).2.2 ⟨b.val.2,b.property⟩

/-- Normalization for the group calculation, including the linear correction. -/
def normalized (g : Γ) (b : Pole J) : K :=
  (G.pair b.val.1 ⟨b.val.2,b.property⟩).read (p g b.val.1) (G.row b.val.1 g (1,0,0)).2.2

/-- At the endpoint path the unpunctured reading is its compact displacement. -/
theorem marked (g : Γ) (j : J) :
    G.row j g (1,0,0) = (1,p g j,(G.row j g (1,0,0)).2.2) := by
  have hp := G.path_proj g j (1,0,0)
  simp only [one_smul,map_zero,add_zero,Prod.mk.injEq] at hp
  exact Prod.ext hp.1 (Prod.ext hp.2 rfl)

/-- Arithmetic action on a lift of an absolute compact cycle. -/
theorem closed (g : Γ) (j : J) (v : V) (w : Punct j → K) :
    (G.row j g (0,v,w)).2 = (ρ g v,(G.row j g (0,v,w)).2.2) := by
  have he := G.path_proj g j (0,v,w)
  simp only [zero_smul,zero_add,Prod.mk.injEq] at he
  exact Prod.ext he.2 rfl

include G in
/-- On every assigned pair the same Tate multiplier acts on the form. -/
theorem absolute (g : Γ) (j : J) (k : Punct j) (v u : V) :
    P.ψ (ρ g v) (ρ g u) = (τ g : K) * P.ψ v u := by
  have he := G.equiv g j k v 0 0 u (ρ g u) (by simp only [zero_smul,zero_add,G.C.compact])
  rw [G.closed,(G.pair j k).absolute,(G.pair j k).absolute,mul_left_comm (τ g : K)] at he
  exact mul_left_cancel₀ (G.pair j k).hα he

/-- The closed action in a puncture direction follows from the pairing
and the actual displacement of the unit path. -/
theorem closed_shift (g : Γ) (j : J) (k : Punct j) (v : V) (w : Punct j → K) :
    (G.pair j k).read (ρ g v) (G.row j g (0,v,w)).2.2 =
      (τ g : K) * (G.pair j k).read v w + P.ψ (p g k.val) (ρ g v) := by
  apply (G.pair j k).normalize
  rw [← G.closed]
  apply G.equiv
  simp only [one_smul,map_zero,add_zero,G.C.unit]

end Geometry
end OddZeta.V3.Symplectic

#lint+ docBlameThm
