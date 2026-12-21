module

import Batteries.Tactic.Lint
public import OddZeta.V3.DepthBracket

import Mathlib.Tactic.Module

/-! # Restriction of stable bracket trees and the sorted quotient · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Binary


variable {K V W : Type} [Field K] [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W]

/-- On a chosen block of columns an operator restricts to a prescribed matrix. -/
def Acts (i : W →ₗ[K] V) (A : Module.End K V) (B : Module.End K W) : Prop :=
  ∀ w, A (i w) = i (B w)

variable {i : W →ₗ[K] V} {X Y D : Module.End K V} {x y d : Module.End K W}

/-- Restriction commutes with weighted sums. -/
theorem Acts.smul (hx : Acts i X x) (a : K) : Acts i (a • X) (a • x) := by
  intro w
  simp [hx w]

/-- Restriction is additive. -/
theorem Acts.add (hx : Acts i X x) (hy : Acts i Y y) : Acts i (X + Y) (x + y) := by
  intro w
  simp [hx w, hy w]

/-- Restriction is compatible with commutators. -/
theorem Acts.comm (hx : Acts i X x) (hy : Acts i Y y) :
    Acts i (X*Y-Y*X) (x*y-y*x) := by
  intro w
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, hx _, hy _, map_sub]

/-- A tree restricts by the same substitution on each finite path. -/
theorem Tree.restrict (t : Tree) (hx : Acts i X x) (hy : Acts i Y y) (hd : Acts i D d) :
    Acts i (t.act X Y D) (t.act x y d) := by
  induction t with
  | pair => exact hd
  | pre t ih => exact hx.comm ih
  | post t ih => exact ih.comm hy
  | join s t a b => exact a.comm b

/-- All bracket trees constructed inside the stabilizer preserve the orbit ideal. -/
theorem Tree.stable {S : Set (Module.Dual K V)} (t : Tree)
    (hx : X ∈ TensorRow.stable S) (hy : Y ∈ TensorRow.stable S)
    (hd : D ∈ TensorRow.stable S) : t.act X Y D ∈ TensorRow.stable S := by
  induction t with
  | pair => exact hd
  | pre t ih => exact TensorRow.bracket hx ih
  | post t ih => exact TensorRow.bracket ih hy
  | join s t a b => exact TensorRow.bracket a b

/-- The adjacent operator is a linear combination of the two shifts. -/
def jump (F Z : Module.End K W) (a b : K) : Module.End K W := a • F + b • Z

/-- Alternating determinant formula with no sorting imposed. -/
theorem jump_comm (F Z : Module.End K W) (a b c e : K) :
    jump F Z a b * jump F Z c e - jump F Z c e * jump F Z a b =
      (a * e - c * b) • (F * Z - Z * F) := by
  simp only [jump, add_mul, mul_add]
  simp only [smul_mul_assoc, mul_smul_comm]
  module

variable {F Z : Module.End K W}

/-- A linear combination of shifts preserves the corner on sorted paths. -/
theorem jump_preserves (hz : Z * F = 0) (a b : K) : Preserves F Z (jump F Z a b) := by
  constructor
  · exact ⟨a • F, by simp [jump, add_mul, hz]⟩
  · exact ⟨b • Z, by simp [jump, mul_add, hz]⟩

/-- A scalar sibling commutator lies in the corner on sorted paths. -/
theorem jump_corner (hz : Z * F = 0) (c : K) : Corner F Z (c • (F * Z - Z * F)) := by
  exact ⟨c • 1, by simp [hz]⟩

/-- All sorted readings are fixed, including arbitrary higher coefficient weights. -/
theorem Tree.sorted_fixed (t : Tree) (ht : ¬Sorted t.read) (hz : Z * F = 0)
    {a b c e k : K} (hx : Acts i X (jump F Z a b)) (hy : Acts i Y (jump F Z c e))
    (hd : Acts i D (k • (F * Z - Z * F))) (w : W) :
    t.act X Y D (i w) = 0 := by
  rw [t.restrict hx hy hd w, t.inverted ht hz (jump_preserves hz a b)
    (jump_preserves hz c e) (jump_corner hz k)]
  exact map_zero i

end OddZeta.V3.Binary

#lint+ docBlameThm
