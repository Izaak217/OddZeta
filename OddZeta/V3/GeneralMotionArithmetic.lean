module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionProjection
public import OddZeta.V3.BetaMotionFull

/-! # Kummer projection on the full product of Jacobians · v3.0.0

There is one marked product point. Its endomorphism translates
are computed from the same system of division roots. We do not
decompose the product by simple factors and do not require the
endomorphism algebra to be commutative.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

open Module
open Beta (TateModule Rotation)
open Beta.TateModule (embed)
open Elliptic (rationalPoints)

/-- The marked product over the chosen finite field of definition. -/
structure Arithmetic (Γ R I : Type) [Group Γ] [Fintype R] [Fintype I] where
  /-- Geometric points, finite generation and dyadic markings. -/
  T : TateModule Γ R
  /-- Complete and faithful torsion markings. -/
  full : T.Full
  /-- The original rational Tate action. -/
  ρ : Γ →* End ℚ_[2] (R → ℚ_[2])
  /-- This is the extension of the marked integral action. -/
  action : ∀ g v, T.act ℚ_[2] g v = ρ g v
  /-- The marked point on the product. -/
  point : rationalPoints T.τ
  /-- Its integral division readings. -/
  z : Γ → R → ℤ_[2]
  /-- The readings are computed by actual roots of the marked point. -/
  lifts : T.Lifts (fun _ : Unit => point) (fun g _ => z g)
  /-- Integral geometric endomorphisms over the common field.
  The rotation interface only requires equivariance on points and torsion. -/
  geom : I → Rotation T
  /-- Their actions on the rational Tate module. -/
  e : I → End ℚ_[2] (R → ℚ_[2])
  /-- Compatibility with the integral markings. -/
  marked : ∀ i v, e i (embed ℚ_[2] v) = embed ℚ_[2] ((geom i).lattice v)
  /-- Semisimplicity and the rational commutant theorem. -/
  faltings : Faltings ρ e

namespace Arithmetic

variable {Γ R I : Type} [Group Γ] [Fintype R] [Fintype I] (D : Arithmetic Γ R I)

/-- Rational displacement of the marked product point. -/
def x (g : Γ) : R → ℚ_[2] := embed ℚ_[2] (D.z g)

/-- Integral endomorphism translates of the product point. -/
def points (i : I) := (D.geom i).rational D.point

/-- The integral division vector for each translated point. -/
def translations (g : Γ) (i : I) := (D.geom i).lattice (D.z g)

/-- The whole action on first displacement coordinates is crossed. -/
theorem crossed : Crossed D.ρ D.x := by
  intro g h
  have he : D.z (g*h) = D.z g + D.T.lattice g (D.z h) :=
    D.T.crossed D.full D.lifts g h ()
  rw [x,x,x,he,TateModule.embed_add,D.T.embed_lattice,D.action]

/-- The geometric endomorphism applied to each original root
provides the Kummer markings of all the translated points. -/
theorem translated : D.T.Lifts D.points D.translations :=
  fun a i => (D.geom i).lifts D.lifts 1 a ()

/-- Condition (2) on the rational endomorphism space implies
integral independence of the chosen endomorphism translates. -/
theorem of_evaluation {E U : Type} [AddCommGroup E] [Module ℚ E]
    [AddCommGroup U] [Module ℚ U] (basis : I → E) (hb : LinearIndependent ℚ basis)
    (free : rationalPoints D.T.τ →+ U) (evaluate : E →ₗ[ℚ] U)
    (he : ∀ i, free (D.points i) = evaluate (basis i)) (hi : Function.Injective evaluate) :
    LinearIndependent ℤ D.points := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hs : ∑ j, (c j : ℚ) • (evaluate ∘ basis) j = 0 := by
    simpa only [map_sum,map_zsmul,he,map_zero,Function.comp_apply,Int.cast_smul_eq_zsmul]
      using congrArg free hc
  exact Int.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp (hb.map' evaluate
    (LinearMap.ker_eq_bot.mpr hi)) _ hs i)

/-- The dyadic Kummer injection eliminates each projected coboundary
using the integral point family and the finite division markings. -/
theorem nonsplit (hi : LinearIndependent ℤ D.points) (b : I → ℚ_[2]) (u : R → ℚ_[2])
    (hb : ∀ g, ∑ i, b i • D.e i (D.x g) = D.ρ g u-u) : b = 0 := by
  apply D.T.independent_over D.translated hi b u
  intro g
  rw [D.action,← hb]
  apply Finset.sum_congr rfl
  intro i _
  rw [x,D.marked]
  rfl

/-- The translated first coordinates span the full rational module
for every chosen origin, including the fixed point of Frobenius. -/
theorem span (hi : LinearIndependent ℤ D.points) (v : R → ℚ_[2]) :
    Submodule.span ℚ_[2] (Set.range (centered D.ρ D.x v)) = ⊤ :=
  D.faltings.span D.crossed (D.nonsplit hi) v

end Arithmetic
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
