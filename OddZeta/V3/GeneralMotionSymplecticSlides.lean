module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticMarking
public import OddZeta.V3.EllipticAffine

/-! # Density of rational transvections with the Tate normalization · v3.0.0

Polynomial interpolation first extends the slide parameter and then
the direction. The rational span argument is independent of the
number of compact coordinates.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Sp slide Perfect)
open GeneralMotion (Regular PolynomialMap)

variable {K V V₀ : Type} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [AddCommGroup V₀] [Module ℚ V₀]
    {P₀ : Form ℚ V₀} {P : Form K V}

/-- Regular tests restrict to scalar polynomial tests on every affine line. -/
theorem line_test {F Y : Type} [Field F] [AddCommGroup Y] [Module F Y]
    {f : Y → F} (hf : Regular f) : Elliptic.LineTest F f := by
  induction hf with
  | const c => exact .const c
  | linear L => exact .linear L
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik

namespace RationalMark

variable (M : RationalMark P₀ P)

include M in
/-- The marked rational vectors are polynomially dense after extension. -/
theorem vector_dense {f : V → K} (hf : Regular f) (hz : ∀ x, f (M.vec x) = 0) (v : V) :
    f v = 0 := by
  have hv : v ∈ Submodule.span K (Set.range M.vec) := by
    rw [M.spans]
    exact Submodule.mem_top
  refine Elliptic.LineTest.span (S := Set.range M.vec) ⟨0,map_zero M.vec⟩ ?_ hv (line_test hf) ?_
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact ⟨x+y,map_add M.vec x y⟩
  · rintro _ ⟨x,rfl⟩
    exact hz x

omit [CharZero K] in
/-- The slide is a polynomial map in its direction at each fixed parameter. -/
theorem slide_polynomial [FiniteDimensional K V] (P : Form K V) (a : K) :
    PolynomialMap K (fun x => slide P x a) := by
  let B : V →ₗ[K] V →ₗ[K] End K V := LinearMap.smulRightₗ.comp P.ψ
  have hl := PolynomialMap.linear (LinearMap.id (R := K) (M := V))
  have ht : PolynomialMap K (fun x => Compact.T P x) := hl.pair hl B
  exact (PolynomialMap.const (1 : End K V)).add (ht.smul (.const a))

/-- At a rational direction the unbounded integer slide parameters
after rescaling suffice for interpolation. -/
theorem parameter {f : End K V → K} (hf : Regular f) (x : V₀)
    (hz : ∀ a : ℚ, f (M.op (slide P₀ x a)) = 0) (s : K) :
    f (slide P (M.vec x) s) = 0 := by
  apply ((line_test hf) 1 (Compact.T P (M.vec x))).on_multiples
    (inv_ne_zero M.nonzero) _ s
  intro n
  have h := hz (n : ℚ)
  rw [M.transvection,Rat.cast_natCast] at h
  exact h

/-- Identities tested on rational slides hold on every slide. -/
theorem slide_dense [FiniteDimensional K V] {f : End K V → K} (hf : Regular f)
    (hz : ∀ x a, f (M.op (slide P₀ x a)) = 0) (x : V) (a : K) :
    f (slide P x a) = 0 :=
  M.vector_dense ((slide_polynomial P a).pull hf)
    (fun y => M.parameter hf y (hz y) a) x

end RationalMark
end OddZeta.V3.Symplectic

#lint+ docBlameThm
