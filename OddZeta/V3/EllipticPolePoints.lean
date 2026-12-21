module

import Batteries.Tactic.Lint
public import OddZeta.V3.EllipticArithmetic
import Mathlib.Tactic.Abel

/-! # Kummer displacement for a doubled pole divisor · v3.0.0

Changing a division point by a torsion point has no effect after
restriction to the kernel of the marked plane. This identifies the
Kummer displacement of the pole divisor with twice the displacement
of the original endpoint, with independently chosen division paths.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Elliptic

variable {Γ D : Type} [Group Γ] {ρ : Γ →* (V ℚ_[2] ≃ₗ[ℚ_[2]] V ℚ_[2])}

/-- If the base point has order dividing two, the difference of the
opposite translates is twice the original endpoint difference. -/
theorem pole_difference {A : Type} [AddCommGroup A] (P Q : A) (hq : (2 : ℕ) • Q = 0) :
    (P+Q) - (-(P+Q)) = (2 : ℕ) • (P-Q) := by
  rw [sub_neg_eq_add, ← two_nsmul, smul_add, smul_sub, hq, add_zero, sub_zero]

namespace TatePlane

variable (T : TatePlane ρ)

/-- The marked Tate basis covers all geometric torsion points at each level. -/
def Full : Prop :=
  ∀ a : ℕ, ∀ y : T.A, (2^a : ℕ) • y = 0 → ∃ x, T.deck a x = y

/-- Triviality on the rational plane implies triviality on the integral lattice. -/
theorem lattice_fixed {g : Γ} (hg : ρ g = 1) (x : V ℤ_[2]) : T.lattice g x = x := by
  apply includeV_injective
  rw [T.rational, hg]
  rfl

/-- An element of the absolute kernel fixes every point of dyadic torsion. -/
theorem torsion_fixed (hf : T.Full) {g : Γ} (hg : ρ g = 1) (a : ℕ)
    (y : T.A) (hy : (2^a : ℕ) • y = 0) : T.τ g y = y := by
  obtain ⟨x,rfl⟩ := hf a y hy
  rw [T.deck_action, T.lattice_fixed hg]

/-- On the absolute kernel the Kummer displacement of a multiple is
the multiple of the original displacement, for all choices of division points. -/
theorem multiple (hf : T.Full) {p : D → rationalPoints T.τ} {u v : Γ → D → V ℤ_[2]}
    (hu : T.Lifts p u) (n : ℕ) (hv : T.Lifts (fun j => n • p j) v)
    {g : Γ} (hg : ρ g = 1) (j : D) : v g j = n • u g j := by
  apply T.deck_ext
  intro a
  obtain ⟨r,hr,er⟩ := hu a j
  obtain ⟨s,hs,es⟩ := hv a j
  have hk : (2^a : ℕ) • (s - n • r) = 0 := by
    rw [smul_sub, smul_comm _ n r, hr, hs]
    exact sub_self _
  have he := T.torsion_fixed hf hg a _ hk
  rw [map_sub, map_nsmul, es, er, smul_add] at he
  rw [map_nsmul]
  calc
    _ = (T.deck a (v g j) + s - (n • T.deck a (u g j) + n • r)) -
        (s - n • r) + n • T.deck a (u g j) := by abel
    _ = _ := by rw [he, sub_self, zero_add]

end TatePlane

/-- A marked comparison with the dual endpoint path between the poles.
The divisor has already been identified in the rational point group. -/
structure PoleMarking {c : Γ → D → V ℚ_[2]} (M : Marking ρ c)
    (d : Γ → D → V ℚ_[2]) where
  /-- The finite-level markings see every torsion point. -/
  full : M.plane.Full
  /-- Integral displacements for the doubled points. -/
  z : Γ → D → V ℤ_[2]
  /-- Each path has an independently chosen division point at each level. -/
  lifts : M.plane.Lifts (fun j => (2 : ℕ) • M.p j) z
  /-- Possible choice of a different rational origin for the dual paths. -/
  offset : D → V ℚ_[2]
  /-- Arithmetic reading of those paths in the chosen rational origins. -/
  read : ∀ g j, d g j = includeV (z g j) + (ρ g (offset j) - offset j)

/-- The relative path between the poles has twice the first displacement. -/
theorem PoleMarking.double {c d : Γ → D → V ℚ_[2]} {M : Marking ρ c}
    (N : PoleMarking M d) {g : Γ} (hg : ρ g = 1) (j : D) :
    d g j = (2 : ℕ) • c g j := by
  have he := M.plane.multiple N.full M.lifts 2 N.lifts hg j
  rw [N.read, M.read, he, map_nsmul, hg]
  simp

end OddZeta.V3.Elliptic

#lint+ docBlameThm
