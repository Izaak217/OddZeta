module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionArithmetic
public import OddZeta.V3.BetaMotionPairing
public import OddZeta.V3.BetaMotionPoleMarking
import Mathlib.Tactic.Ring

/-! # The action on one marked path with all retained poles · v3.0.0

Each endpoint occurs just once as the first relative coordinate
of a path row. Its punctures give all the associated central
coordinates. Equivariance of the duality pairing is required on
closed cycles, and determines the otherwise unknown action from
that compact layer to punctures.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

/-- Combine a path index with one of its retained punctures. -/
def pole {n : ℕ} {D : Type} [LinearOrder D] (j : D) (k : Punct n j) : Pole n D :=
  ⟨(j,k.val),k.property⟩

variable {Γ K I S : Type} [Group Γ] [Field K] [Algebra ℚ_[2] K] [CommGroup S]
    {q : I → ℕ} {J : I → Type} [∀ i, LinearOrder (J i)] {π : Γ →* S} {τ : Γ →* Kˣ}
    {P : ∀ i, Polarization K (q i)} {p : Γ → First K q J} {d : Γ → Dual K q J}

/-- The two relative actions and the comparison pairing on their
closed and compact layers. No group law for puncture entries is assumed. -/
structure Relative (D : Arithmetic π τ P p) (d : Γ → Dual K q J) where
  /-- The marked action on a single punctured relative path. -/
  row : ∀ i (j : J i), Γ →* (PathRow K (q i) j ≃ₗ[K] PathRow K (q i) j)
  /-- The marked compact relative action for the two poles. -/
  dual : ∀ i, Pole (q i) (J i) → Γ →* (PoleRow K (q i) ≃ₗ[K] PoleRow K (q i))
  /-- The scalar of the pairing line. -/
  multiplier : Γ → K
  /-- Closed cycles against the path between the chosen poles. -/
  pair : ∀ i (j : J i) (k : Punct (q i) j), Pairing (P i) k
  /-- The unpunctured quotient of each marked path. -/
  path_proj : ∀ g i j y, ((row i j g y).1,(row i j g y).2.1) =
    (y.1,y.1 • p g i j + diagonal (D.M i).B.χ g y.2.1)
  /-- The compact relative extension of each marked pole difference. -/
  pole_proj : ∀ g i b y, dual i b g y =
    (y.1,y.1 • d g i b + diagonal (D.M i).B.χ g y.2)
  /-- Equivariance of the pairing with values in a Tate line. -/
  equiv : ∀ g i j k v w y,
    (pair i j k).B (row i j g (0,v,w)).2 (dual i (pole j k) g y) =
      multiplier g * (pair i j k).B (v,w) y

/-- Independent geometric division markings of the dual paths. -/
abbrev PoleMarkings (D : Arithmetic π τ P p) (d : Γ → Dual K q J) :=
  ∀ i, PoleMarking (D.M i) (fun g => d g i)

namespace Relative

variable {D : Arithmetic π τ P p} (R : Relative D d)

/-- The actual, unscaled puncture components of the moved marked paths. -/
def raw (g : Γ) : Centre K q J := fun i b =>
  (R.row i b.val.1 g (1,0,0)).2.2 ⟨b.val.2,b.property⟩

/-- Scale converting the puncture coordinate to the bracket convention. -/
def scale (i : I) (b : Pole (q i) (J i)) : K :=
  (R.pair i b.val.1 ⟨b.val.2,b.property⟩).normalizer

/-- The same coordinates in the normalization used by the arithmetic calculation. -/
def normalized (g : Γ) : Centre K q J := fun i b => R.scale i b * R.raw g i b

/-- The arithmetic path image has the actual endpoint reading in the middle. -/
theorem marked (g : Γ) (i : I) (j : J i) :
    R.row i j g (1,0,0) = (1,p g i j,(R.row i j g (1,0,0)).2.2) := by
  have hp := R.path_proj g i j (1,0,0)
  have hz : diagonal (D.M i).B.χ g 0 = 0 := by funext a; simp [diagonal]
  simp only [one_smul,hz,add_zero,Prod.mk.injEq] at hp
  exact Prod.ext hp.1 (Prod.ext hp.2 rfl)

omit [∀ i, LinearOrder (J i)] in
/-- Triviality of the absolute action in split coordinates. -/
theorem fixed (D : Arithmetic π τ P p) {h : Γ} (hh : h ∈ π.ker) (i : I)
    (v : Plane K (q i)) : diagonal (D.M i).B.χ h v = v := by
  funext r
  rw [diagonal,D.pure h hh,Units.val_one,one_mul]

/-- On the pure kernel the compact part of a closed lift is fixed. -/
theorem closed {h : Γ} (hh : h ∈ π.ker) (i : I) (j : J i)
    (v : Plane K (q i)) (w : Punct (q i) j → K) :
    (R.row i j h (0,v,w)).2 = (v,(R.row i j h (0,v,w)).2.2) := by
  have he := R.path_proj h i j (0,v,w)
  simp only [zero_smul,zero_add,fixed D hh,Prod.mk.injEq] at he
  exact Prod.ext he.2 rfl

/-- The pairing multiplier is forced to be one at every retained puncture. -/
theorem multiplier_fixed {h : Γ} (hh : h ∈ π.ker) (i : I) (j : J i)
    (k : Punct (q i) j) : R.multiplier h = 1 := by
  apply (R.pair i j k).fixed k.val.2
  intro v u
  refine ⟨(R.row i j h (0,v,0)).2.2,?_⟩
  have he := R.equiv h i j k v 0 (0,u)
  rw [R.closed hh,R.pole_proj] at he
  simpa only [zero_smul,zero_add,fixed D hh] using he

variable [CharZero K]

/-- The off-diagonal action on a compact lift follows from the dual
division marking and invariance of the marked pairing. -/
theorem closed_shift (L : PoleMarkings D d) {h : Γ} (hh : h ∈ π.ker)
    (i : I) (j : J i) (k : Punct (q i) j) (v : Plane K (q i)) (w : Punct (q i) j → K) :
    (R.pair i j k).normalizer * ((R.row i j h (0,v,w)).2.2 k - w k) =
      (P i).ψ (rotate (P i).ζ (index k.val.2) (p h i k.val.1)) v := by
  apply (R.pair i j k).normalize
  have he := R.equiv h i j k v w (1,0)
  have hd : d h i (pole j k) =
      (2 : ℕ) • rotate (P i).ζ (index k.val.2) (p h i k.val.1) :=
    (L i).double (D.pure _ hh i) (pole j k)
  rw [R.closed hh,R.pole_proj,R.multiplier_fixed hh i j k,one_mul] at he
  simpa only [one_smul,fixed D hh,add_zero,hd] using he

end Relative
end OddZeta.V3.Beta

#lint+ docBlameThm
