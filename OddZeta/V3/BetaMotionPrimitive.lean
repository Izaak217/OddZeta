module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionSelect
import Mathlib.Tactic.Ring

/-! # A marked primitive factor and its individual eigenlines · v3.0.0

The geometric input is a module of points modulo torsion for a
primitive factor, together with the action of the cyclotomic field
and its splitting embeddings. No assertion about independence of
Galois displacements is part of this input.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

open Finset
open Elliptic (rationalPoints)
open TateModule (embed)

/-- A primitive quotient with its point and Tate markings. -/
structure Primitive (Γ K J : Type) [Group Γ] [Field K] [Algebra ℚ_[2] K] where
  /-- The degree of this factor. -/
  n : ℕ
  /-- The endomorphism field of the chosen cyclic action. -/
  E : Type
  /-- Field structure on the primitive part of the cyclic algebra. -/
  [field : Field E]
  /-- The rationalized point module with torsion removed. -/
  U : Type
  /-- The group structure on projected points. -/
  [group : AddCommGroup U]
  /-- The action of the endomorphism field. -/
  [moduleE : Module E U]
  /-- The rotation in the endomorphism field. -/
  ω : E
  /-- The splitting embeddings. -/
  σ : Fin n → E →+* K
  /-- Distinct embeddings give distinct eigenvalues. -/
  separate : Function.Injective (fun i => σ i ω)
  /-- The primitive arithmetic factor, with its integral coordinates. -/
  T : TateModule Γ (Fin n)
  /-- The rotation acts on geometric points and torsion. -/
  R : Rotation T
  /-- The splitting identifies all eigenlines. -/
  B : Eigenbasis R (fun i => σ i ω)
  /-- Passage from rational points to the rationalized point module. -/
  free : rationalPoints T.τ →+ U
  /-- Endomorphisms act compatibly on these two point groups. -/
  rotate : ∀ p, free (R.rational p) = ω • free p
  /-- Actual projected endpoints, allowing the prescribed integral multiples. -/
  point : J → rationalPoints T.τ

attribute [instance] Primitive.field Primitive.group Primitive.moduleE

variable {Γ K J L : Type} [Group Γ] [Field K] [Algebra ℚ_[2] K]

namespace Primitive

variable (A : Primitive Γ K J)

/-- The sole point independence condition, over the primitive field modulo torsion. -/
def Independent : Prop := LinearIndependent A.E (fun j => A.free (A.point j))

/-- A comparison of the projected division markings with one line of
actual path coordinates. Different splittings may change a coboundary. -/
structure Comparison (e : L → J) (χ : Γ →* Kˣ) (x : Γ → L → K) where
  /-- Integrated geometric lifts on the target. -/
  z : Γ → L → Fin A.n → ℤ_[2]
  /-- Division coordinates for the actual projected points. -/
  lifts : A.T.Lifts (A.point ∘ e) z
  /-- The target eigenline. -/
  i : Fin A.n
  /-- Agreement of Galois characters. -/
  same : A.B.χ i = χ
  /-- The scalar from the covering map and choice of basis. -/
  scale : L → K
  /-- The projection is nonzero on the selected line. -/
  nz : ∀ j, scale j ≠ 0
  /-- Possible shifts of the endpoint splittings. -/
  shift : L → K
  /-- Comparison in the compact quotient. -/
  read : ∀ g j, A.B.e (embed K (z g j)) i =
    scale j * x g j + ((χ g : K) - 1)*shift j

variable [CharZero K] [Fintype L] {e : L → J} {χ : Γ →* Kˣ} {x : Γ → L → K}

/-- No linear combination of actual columns on one primitive eigenline
can be a coboundary unless all its coefficients vanish. -/
theorem nonsplit (h : A.Independent) (he : Function.Injective e)
    (C : A.Comparison e χ x) (b : L → K) (u : K)
    (hb : ∀ g, ∑ j, b j * x g j = ((χ g : K)-1)*u) : b = 0 := by
  let d := fun j => b j / C.scale j
  have hd (j : L) : d j * C.scale j = b j := div_mul_cancel₀ _ (C.nz j)
  have hp : LinearIndependent A.E (fun j => A.free ((A.point ∘ e) j)) :=
    LinearIndependent.comp h _ he
  have hi := A.R.orbit_independent A.free A.ω A.rotate hp A.σ A.separate
  have hz : d = 0 := by
    apply A.B.projected A.separate C.lifts hi C.i d (u + ∑ j, d j * C.shift j)
    intro g
    rw [C.same, mul_add, ← hb, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [C.read, mul_add, ← mul_assoc, hd, mul_left_comm (d j)]
  funext j
  rw [← hd, hz, Pi.zero_apply, zero_mul]

end Primitive
end OddZeta.V3.Beta

#lint+ docBlameThm
