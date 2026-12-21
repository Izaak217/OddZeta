module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionHeightAbel
public import OddZeta.V3.GeneralMotionHeightUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Divisor identities and canonical height comparison · v3.0.0

Use divisor pull-push, the degree map of the projective line and
pointwise Weil height identities. Their errors are kept separate
until a particular integral endomorphism has been fixed.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

namespace Height


variable {I T X U : Type} [Fintype I] [AddCommGroup X]
    [AddCommGroup U] [Module ℚ U]

/-- The divisor and height facts needed on the single curve.
The values of the line-height on the base may be chosen to be
the ordinary logarithmic projective heights. -/
structure Comparison (A : Abel I T X) (π : X →+ U) where
  /-- The divisor class group. -/
  Pic : Type
  /-- Additive structure of divisor classes. -/
  [classes : AddCommGroup Pic]
  /-- Pullback of the hyperplane class on the line. -/
  line : Pic
  /-- Pullback by the geometric involution. -/
  inv : Pic → Pic
  /-- Degree, equivalently the class of a pushforward on the projective line. -/
  degree : Pic → ℤ
  /-- Pull-push for the double cover. -/
  push : ∀ c, c + inv c = degree c • line
  /-- Pullbacks of the fixed symmetric ample class along the marked maps. -/
  D : (I → ℤ) → Pic
  /-- The doubled Abel map changes sign under the involution. -/
  conjugate : ∀ z, inv (D z) = D (-z)
  /-- Symmetry of the ample class. -/
  symmetric : ∀ z, D (-z) = D z
  /-- Positive degree of a nonconstant pullback. -/
  ample : ∀ z, (∃ t u, A.map z (A.delta t) ≠ A.map z (A.delta u)) → 0 < degree (D z)
  /-- A choice of Weil heights on divisor classes. -/
  H : Pic → T → ℝ
  /-- Multiples of a divisor multiply its Weil height up to bounded error. -/
  multiple : ∀ c (m : ℤ), ∃ C, ∀ t, |H (m • c) t - m * H c t| ≤ C
  /-- The symmetric canonical height pairing. -/
  B : U →ₗ[ℚ] U →ₗ[ℚ] ℝ
  /-- Symmetry of the chosen bilinear form. -/
  pairing : ∀ u v, B u v = B v u
  /-- Height functoriality and canonical height comparison for each map. -/
  canonical : ∀ z, ∃ C, ∀ t,
    |B (π (A.map z (A.delta t))) (π (A.map z (A.delta t))) - H (D z) t| ≤ C

attribute [instance] Comparison.classes

namespace Comparison

variable {A : Abel I T X} {π : X →+ U} (C : Comparison A π)

/-- The doubled divisor class is a multiple of the pullback from the line. -/
theorem divisor (z : I → ℤ) : (2 : ℤ) • C.D z = C.degree (C.D z) • C.line := by
  have he := C.push (C.D z)
  rw [C.conjugate,C.symmetric] at he
  rw [two_zsmul,he]

/-- The pointwise height estimate with the exact factor of one half. -/
theorem estimate (z : I → ℤ) :
    ∃ c : ℝ, ∀ t, |C.B (π (A.map z (A.delta t))) (π (A.map z (A.delta t))) -
        C.H C.line t * ((C.degree (C.D z) : ℝ) / 2)| ≤ c := by
  obtain ⟨a,ha⟩ := C.canonical z
  obtain ⟨b,hb⟩ := C.multiple (C.D z) 2
  obtain ⟨c,hc⟩ := C.multiple C.line (C.degree (C.D z))
  refine ⟨a + (b+c)/2,fun t => ?_⟩
  have h₁ := abs_le.mp (ha t)
  have h₂ := abs_le.mp (hb t)
  have h₃ := abs_le.mp (hc t)
  rw [C.divisor,Int.cast_ofNat] at h₂
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂,h₃]

/-- Convert the geometric height data to the polarized matrix argument. -/
def slopes : Estimate I T U where
  h := C.H C.line
  p := fun t i => π (A.e i (A.delta t))
  B := C.B
  symmetric := C.pairing
  d z := C.degree (C.D z) / (2 : ℚ)
  positive z hz := div_pos (Int.cast_pos.mpr (C.ample z (A.nonconstant hz))) (by norm_num)
  bound z := by
    obtain ⟨c,hc⟩ := C.estimate z
    refine ⟨c,fun t => ?_⟩
    rw [← A.evaluate,Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat]
    exact hc t

/-- At all sufficiently large heights the geometric endomorphism
images of the doubled Abel class are independent modulo torsion. -/
theorem uniform :
    ∃ h : ℝ, ∀ t, h ≤ C.H C.line t →
      LinearIndependent ℚ (fun i => π (A.e i (A.delta t))) :=
  C.slopes.uniform

end Comparison

end Height
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
