module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionTate

/-! # Endomorphisms of all division covers · v3.0.0

Only the unrotated endpoint requires a marked lift. Applying the
geometric endomorphism to those roots supplies marked division
points of every translate under the cyclic group.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

open Elliptic (rationalPoints)

variable {Γ R J : Type} [Group Γ] [Fintype R] {T : TateModule Γ R}

/-- A geometric rotation and its action on every division marking. -/
structure Rotation (T : TateModule Γ R) where
  /-- The geometric endomorphism. -/
  turn : T.A →+ T.A
  /-- The endomorphism is defined over the base field. -/
  fixed : ∀ g x, T.τ g (turn x) = turn (T.τ g x)
  /-- The integral action on Tate coordinates. -/
  lattice : (R → ℤ_[2]) → R → ℤ_[2]
  /-- Compatibility with all torsion markings. -/
  marked : ∀ a v, turn (T.deck a v) = T.deck a (lattice v)

namespace Rotation

variable (D : Rotation T)

/-- The restriction of rotation to rational points. -/
def rational : rationalPoints T.τ →+ rationalPoints T.τ where
  toFun u := ⟨D.turn u.val, fun g => (D.fixed g _).trans (congrArg D.turn (u.property g))⟩
  map_zero' := Subtype.ext (map_zero D.turn)
  map_add' u v := Subtype.ext (map_add D.turn u.val v.val)

/-- Markings for arbitrary powers, obtained by rotating the original roots. -/
theorem lifts {p : J → rationalPoints T.τ} {z : Γ → J → R → ℤ_[2]}
    (hz : T.Lifts p z) (m : ℕ) :
    T.Lifts (fun j => (D.rational^[m]) (p j))
      (fun g j => (D.lattice^[m]) (z g j)) := by
  induction m with
  | zero => exact hz
  | succ m ih =>
    intro a j
    obtain ⟨u,hu,he⟩ := ih a j
    refine ⟨D.turn u,?_,?_⟩
    · rw [← map_nsmul, hu]
      dsimp only
      rw [Function.iterate_succ_apply']
      rfl
    · intro g
      rw [D.fixed, he, map_add, D.marked]
      dsimp only
      rw [Function.iterate_succ_apply']

/-- The points on an entire finite segment of a rotation orbit. -/
def points (n : ℕ) (p : J → rationalPoints T.τ) (v : J × Fin n) : rationalPoints T.τ :=
  (D.rational^[v.2.val]) (p v.1)

/-- The simultaneous displacements on a finite segment of a rotation orbit. -/
def translations (n : ℕ) (z : Γ → J → R → ℤ_[2]) (g : Γ) (v : J × Fin n) : R → ℤ_[2] :=
  (D.lattice^[v.2.val]) (z g v.1)

/-- These finite segments share a single set of division markings. -/
theorem orbit_lifts {p : J → rationalPoints T.τ} {z : Γ → J → R → ℤ_[2]}
    (hz : T.Lifts p z) (n : ℕ) : T.Lifts (D.points n p) (D.translations n z) :=
  fun a v => D.lifts hz v.2.val a v.1

end Rotation
end OddZeta.V3.Beta

#lint+ docBlameThm
