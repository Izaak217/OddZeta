module

import Batteries.Tactic.Lint
public import OddZeta.IntegralExtension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # OddZeta.IntegralRows · v0.3.1

The odd extensions in the revised argument of §3.4. No comparison on
morphism spaces is a premise of the three applications at the end of this
file. Instead the geometric data include an integral realization and
the injectivity of the maps on finite coefficients.
-/

@[expose] public section

namespace OddZeta.IntegralExtension

open PrimeLogs

/-- Data of the restricted integral extension and its finite realizations.
The rational class lives in A. The integral class over the extension lives
in B. The comparison of cocycles allows a change of splitting. -/
structure Comparison (s : Order) (b : Gamma → ℚ_[2]) where
  /-- Rational extension group before restriction. -/
  A : Type
  /-- Additive structure on the rational extension group. -/
  [addA : AddCommGroup A]
  /-- Rational scalars on extension classes. -/
  [modA : Module ℚ A]
  /-- Integral group after restriction. -/
  B : Type
  /-- The integral group may have torsion. -/
  [addB : AddCommGroup B]
  /-- Finite generation is used only after passing to the free quotient. -/
  [fgB : Module.Finite ℤ B]
  /-- The restricted Galois group. -/
  J : Subgroup Gamma
  /-- The rational extension. -/
  x : A
  /-- A motivic splitting induces a filtered retraction on the Betti basis. -/
  filtered : x = 0 → ∃ y : ℚ, riemannZeta s.val + (y : ℂ) * tau ^ s.val = 0
  /-- Integral representative of a multiple of the restriction. -/
  c : B
  /-- Rationalization followed by norm. -/
  transfer : B →+ A
  /-- Denominator in the restricted class. -/
  d : ℤ
  /-- The multiple used to clear the denominators is nonzero. -/
  hn : d ≠ 0
  /-- Restriction followed by norm multiplies by two. -/
  norm : transfer c = ((2 : ℤ) * d) • x
  /-- An integral lift on the restricted group. -/
  z : J → ℤ_[2]
  /-- The dyadic comparison on the dual extension, in possibly different bases. -/
  compatible : ∃ k w : ℚ_[2], ∀ g : J, (z g : ℚ_[2]) =
    k * b g.val⁻¹ + (((chi g.val).val : ℚ_[2]) ^ s.val - 1) * w
  /-- Realization modulo a dyadic power, viewed in cochains modulo boundaries. -/
  red : ∀ a : ℕ, B →+ Classes J s.val a
  /-- Injectivity after reducing the integral group. -/
  injective : ∀ a : ℕ, 0 < a → ∀ y : B, red a y = 0 → ∃ u : B, y = ((2 : ℤ) ^ a) • u
  /-- The same integral cochain supplies the images at every level. -/
  represents : ∀ a : ℕ, 0 < a → red a c = reduced J s.val a z

attribute [instance] Comparison.addA Comparison.modA Comparison.addB Comparison.fgB

/-- A dyadic retraction gives a primitive for the integral cocycle over
the restricted group. The finite-coefficient test rules this out. -/
theorem Comparison.nonsplit {s : Order} {b : Gamma → ℚ_[2]} (E : Comparison s b) :
    ¬ ∃ u : ℚ_[2], ∀ g, b g + u * tate g ^ s.val = u := by
  rintro ⟨u, hu⟩
  have hc := nontorsion s E.x E.transfer E.d E.hn E.norm E.filtered
  apply no_primitive hc E.z E.red E.injective E.represents
  obtain ⟨k, w, hw⟩ := E.compatible
  refine ⟨w - k * u, fun g => ?_⟩
  have ht : tate g.val⁻¹ = ((chi g.val).val : ℚ_[2]) := by
    rw [← chi_inv, inv_inv]
  rw [hw, eq_sub_of_add_eq (hu g.val⁻¹), ht]
  ring

/-- All equivariant rows vanish. A row with nonzero first entry gives a
retraction. The remaining case uses a nontrivial Tate character. -/
theorem Comparison.zero_row {s : Order} {b : Gamma → ℚ_[2]} (E : Comparison s b)
    (q : Bool → ℚ_[2]) (hq : ∀ g, q false * b g + q true * tate g ^ s.val = q true) :
    q = 0 := by
  by_cases hx : q false = 0
  · obtain ⟨g, hg⟩ := tate_infinite
    have hn : tate g ^ s.val ≠ 1 := by
      intro he
      have hs : s.val = 0 := hg (show tate g ^ s.val = tate g ^ 0 by rw [he, pow_zero])
      exact (Nat.ne_of_gt (lt_trans Nat.zero_lt_one s.property.1)) hs
    have hy : q true = 0 := by
      by_contra he
      apply hn
      apply mul_left_cancel₀ he
      simpa only [hx, zero_mul, zero_add, mul_one] using hq g
    funext i
    cases i
    · exact hx
    · exact hy
  · exfalso
    apply E.nonsplit
    refine ⟨q true / q false, fun g => ?_⟩
    field_simp
    simpa only [mul_comm, mul_assoc, mul_left_comm] using hq g

/-- The part of the geometric input used by the revised paper. No
inclusion on spaces of dyadic morphisms is required. -/
structure Input (R : RowTheory Gamma ℚ_[2]) where
  /-- The split Tate comparison. -/
  split : R.presented Bool (fun g => pairRow (tate g)) (pairRow tau)
  /-- The logarithmic comparison. -/
  relative : ∀ p, AdmitsLog R p
  /-- Off-diagonal terms for the odd extensions. -/
  b : Order → Gamma → ℚ_[2]
  /-- Compatibility with the group law. -/
  comp : ∀ s g h, b s (g*h) = b s h + b s g * tate h ^ s.val
  /-- The selected rows of the odd extensions. -/
  odd : ∀ s, R.presented Bool (fun g => pairRow (b s g)) (pairRow (riemannZeta s.val))
  /-- Comparison for the integral class with its reductions. -/
  integral : ∀ s, Comparison s (b s)

namespace Input

variable {R : RowTheory Gamma ℚ_[2]}

/-- Fill the older morphism-space interface with the zero space. The
vanishing of every equivariant row is a theorem, not an input. -/
noncomputable def rows (E : Input R) : GeometricInput R where
  split := E.split
  relative := E.relative
  b := E.b
  comp := E.comp
  odd := E.odd
  hom _ := {0}
  filtered _ q hq := by
    rw [Set.mem_singleton_iff] at hq
    simp [hq]
  full s q hq := by
    rw [(E.integral s).zero_row q hq]
    exact Submodule.zero_mem _

/-- Theorem 3.1 in the complex Tate coordinate, with the integral data. -/
theorem complex_dual (E : Input R) (test : R.DualTest) :
    AlgebraicIndependent AlgNumbers allValues :=
  E.rows.complex_dual test

/-- Theorem 3.1 in the real coordinates, with the integral data. -/
theorem joint_dual (E : Input R) (test : R.DualTest) :
    AlgebraicIndependent AlgNumbers (fun i => (realValues i : ℂ)) :=
  E.rows.joint_dual test

/-- The separate two-dimensional argument for the seventh value. -/
theorem seventh_dual (E : Input R) (test : R.DualTest) :
    Transcendental ℚ (riemannZeta 7) ∧ Transcendental ℚ (zetaReal 7) ∧
      Irrational (zetaReal 7) :=
  E.rows.seventh_dual test

end Input
end OddZeta.IntegralExtension

#lint+ docBlameThm
