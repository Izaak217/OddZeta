module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterLattice
public import OddZeta.V3.CharacterBaer
public import OddZeta.V3.CharacterDiagram
import Mathlib.Tactic.Ring

/-! # Marked frames inside smooth absolute presentations · v3.0.0

The absolute object uses the common integral Betti lattice, its images
in the arithmetic and complex realizations, and the subspace of de Rham
columns after comparison. The admissibility rule is external. It is
required for common rational subobjects with the original saturated
lattice and algebraic de Rham frame, after undoing the Tate twist. It
does not assign either of the entries of the induced two-column system.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube

open Baer Suspension

namespace Restricted

/-- Restriction of dyadic vector spaces to rational scalars. -/
scoped instance dyadicRat (A : Type) [AddCommGroup A] [Module ℚ_[2] A] : Module ℚ A :=
  Module.compHom A (algebraMap ℚ ℚ_[2])

/-- Restriction of complex vector spaces to rational scalars. -/
scoped instance complexRat (B : Type) [AddCommGroup B] [Module ℂ B] : Module ℚ B :=
  Module.compHom B (algebraMap ℚ ℂ)

/-- Restriction of complex vector spaces to algebraic scalars. -/
scoped instance complexAlg (B : Type) [AddCommGroup B] [Module ℂ B] : Module AlgNumbers B :=
  Module.compHom B (algebraMap AlgNumbers ℂ)

end Restricted

open scoped Restricted

variable {H : Subgroup Gamma} {R : RowTheory H ℚ_[2]}
  {A B : Type} [AddCommGroup A] [Module ℚ_[2] A] [AddCommGroup B] [Module ℂ B]

/-- Absolute realizations with their rational and algebraic structures.
The Betti lattice is represented diagonally in the two coefficient fields. -/
structure Smooth (H : Subgroup Gamma) (A B : Type)
    [AddCommGroup A] [Module ℚ_[2] A] [AddCommGroup B] [Module ℂ B] where
  /-- Original Betti lattice in the two comparison frames. -/
  lattice : Submodule ℤ (A × B)
  /-- Integral cohomology modulo torsion is finitely generated. -/
  [finite : Module.Finite ℤ lattice]
  /-- Algebraic de Rham classes after comparison. -/
  forms : Submodule AlgNumbers B
  /-- Arithmetic action before removing the torus twist. -/
  act : H → Module.End ℚ_[2] A

attribute [instance] Smooth.finite

namespace Smooth

/-- The rational frame in both realizations. -/
def rational (S : Smooth H A B) := Submodule.span ℚ (S.lattice : Set (A × B))

/-- The rational span of the two common marked columns. -/
def space (a : Plane ℚ_[2] →ₗ[ℚ_[2]] A) (b : Plane ℂ →ₗ[ℂ] B) :=
  Submodule.span ℚ ({(a (1,0), b (1,0)), (a (0,1), b (0,1))} : Set (A × B))

/-- Conditions on the two matrices inside an arbitrary absolute object.
The factor from the ordered top torus product is retained explicitly. -/
structure Frame (S : Smooth H A B) (r : ℕ) (a : Plane ℚ_[2] →ₗ[ℚ_[2]] A)
    (b : Plane ℂ →ₗ[ℂ] B) (U : H → Plane ℚ_[2] → Plane ℚ_[2]) (V : Plane ℂ → Plane ℂ) : Prop where
  /-- The selected arithmetic coordinates form a plane. -/
  ar : Function.Injective a
  /-- The selected complex coordinates form a plane. -/
  bt : Function.Injective b
  /-- The two coordinate systems come from the same Betti vectors. -/
  common : space a b ≤ S.rational
  /-- Equivariance of the entire two-dimensional image. -/
  action : ∀ g v, S.act g (a v) = tate g.val ^ r • a (U g v)
  /-- The two de Rham inputs are algebraic with the full torus marking. -/
  algebraic : tau ^ r • b (V (1,0)) ∈ S.forms ∧ tau ^ r • b (V (0,1)) ∈ S.forms

/-- Closure of the geometric realization system under saturated common
subobjects and the inverse Tate twist. -/
structure Admission (O : Operations H R) where
  /-- The admissible smooth absolute systems before any degree selection. -/
  smooth : ∀ {A B : Type} [AddCommGroup A] [Module ℚ_[2] A] [AddCommGroup B] [Module ℂ B],
    Smooth H A B → Prop
  /-- The two realizations and forms descend to the same rational subobject
  with its saturated integral presentation. -/
  subobject : ∀ {A B : Type} [AddCommGroup A] [Module ℚ_[2] A] [AddCommGroup B] [Module ℂ B]
    (S : Smooth H A B), smooth S → ∀ r w (a : Plane ℚ_[2] →ₗ[ℚ_[2]] A)
    (b : Plane ℂ →ₗ[ℂ] B) (u : H → ℚ_[2]) (v : ℂ),
    Frame S r a b (fun g => plane (u g) (tate g.val ^ w)) (plane v (tau ^ w)) →
    Submodule.span ℚ (↑S.lattice ∩ (space a b : Set (A × B))) = space a b →
    Module.Free ℤ (Lattice.cut S.lattice (space a b)) →
    Module.Free ℤ (S.lattice ⧸ Lattice.cut S.lattice (space a b)) →
    O.pair w (fun g => plane (u g) (tate g.val ^ w)) (plane v (tau ^ w))

/-- Saturation and freeness required by the admissibility rule follow
from the original lattice and a common rational frame. -/
theorem Admission.pair {O : Operations H R} (G : Admission O) {S : Smooth H A B}
    (h : G.smooth S) {r w : ℕ} {a : Plane ℚ_[2] →ₗ[ℚ_[2]] A}
    {b : Plane ℂ →ₗ[ℂ] B} {u : H → ℚ_[2]} {v : ℂ}
    (F : Frame S r a b (fun g => plane (u g) (tate g.val ^ w)) (plane v (tau ^ w))) :
    O.extensions.realized w u v := by
  obtain ⟨_,hf,_,hq⟩ := Lattice.free S.lattice (space a b)
  exact G.subobject S h r w a b u v F (Lattice.spans _ _ F.common) hf hq

end Smooth

namespace Residue

variable {K E V : Type} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup V] [Module K V] {d : ℕ} (D : Residue K E V d)

/-- Inclusion in the marked coordinates on the original localization. -/
def columns : Plane K →ₗ[K] E :=
  (LinearMap.fst K K K).smulRight D.unit + (LinearMap.snd K K K).smulRight D.lift

/-- The two marked columns are independent. -/
theorem columns_injective : Function.Injective D.columns := by
  intro x y he
  have h := congrArg D.row he
  have h' := congrArg (fun z => D.A.top (D.res z)) he
  exact Prod.ext (((D.coordinates x.1 x.2).1.symm.trans h).trans (D.coordinates y.1 y.2).1)
    (((D.coordinates x.1 x.2).2.symm.trans h').trans (D.coordinates y.1 y.2).2)

/-- The normalized action on the whole plane follows from the two generators. -/
theorem columns_action {G : Type} [Group G] {δ : G → K} (U : Action D δ) (g : G) (v : Plane K) :
    U.act g (D.columns v) = D.columns (plane (U.entry g) (δ g) v) := by
  change U.act g (v.1 • D.unit + v.2 • D.lift) =
    (v.1 + U.entry g * v.2) • D.unit + (δ g * v.2) • D.lift
  rw [map_add, map_smul, map_smul, U.unit, U.second, smul_add, add_smul, smul_smul,
    smul_smul, mul_comm v.2, mul_comm v.2, add_assoc]

end Residue


end OddZeta.V3.Character.Cube

#lint+ docBlameThm
