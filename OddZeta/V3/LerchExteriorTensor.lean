module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveTensor
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rational coordinates of the alternating weight-two tensor · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Alternating

open Finset
open scoped Classical

open Primitive Symbols
open scoped TensorProduct


variable {V P : Type} [AddCommGroup V] [Module ℂ V] {D : Places V P}

/-- The auxiliary rational vector space is obtained by restricting algebraic scalars. -/
scoped instance (priority := low) rationalModule (V : Type) [AddCommGroup V] [Module ℂ V] :
    Module ℚ V := Module.compHom V (algebraMap ℚ AlgNumbers)

/-- Compatibility of the restricted action with algebraic scalar multiplication. -/
scoped instance (priority := low) rationalTower (V : Type) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℚ AlgNumbers V := IsScalarTower.of_compHom ℚ AlgNumbers V

/-- Scalar extension of the rational additive group underlying logarithmic classes. -/
abbrev Scalars (V : Type) [AddCommGroup V] [Module ℂ V] := ℂ ⊗[ℚ] V

/-- Alternating tensors will be realized inside this ordinary tensor square. -/
abbrev Square (V : Type) [AddCommGroup V] [Module ℂ V] := Scalars V ⊗[ℂ] Scalars V

/-- Each raw logarithmic class can be lifted to the scalar extension, with
rational coordinates in any basis of the rational vector space. -/
theorem lift_exists (U : Universal D.v) :
    ∃ T : V →ₗ[ℂ] Scalars V, ∀ x : AlgNumbers, x ≠ 0 →
      T (D.v (x : ℂ)) = (1 : ℂ) ⊗ₜ[ℚ] D.v (x : ℂ) := by
  apply U (fun x ↦ (1 : ℂ) ⊗ₜ[ℚ] D.v (x : ℂ))
  intro x y hx hy
  change (1 : ℂ) ⊗ₜ[ℚ] D.v ((x : ℂ) * y) = _
  rw [D.bracket x.property y.property (fun h ↦ hx (Subtype.ext h))
    (fun h ↦ hy (Subtype.ext h)),TensorProduct.tmul_add]

/-- The chosen lift. Its values away from the original classes are immaterial. -/
def lift (U : Universal D.v) : V →ₗ[ℂ] Scalars V := (lift_exists U).choose

/-- Evaluation of the lift on a nonzero algebraic complex number. -/
theorem lift_apply (U : Universal D.v) {x : ℂ} (hx : x ∈ AlgNumbers) (hn : x ≠ 0) :
    lift U (D.v x) = (1 : ℂ) ⊗ₜ[ℚ] D.v x :=
  (lift_exists U).choose_spec ⟨x,hx⟩ (fun he ↦ hn (congrArg Subtype.val he))

/-- The ordinary tensor square with the two orders subtracted. -/
def pair (U : Universal D.v) : V →ₗ[ℂ] V →ₗ[ℂ] Square V :=
  letI : AddCommGroup (Square V) := inferInstance
  letI : AddCommGroup (V →ₗ[ℂ] Square V) := inferInstance
  let b : V →ₗ[ℂ] V →ₗ[ℂ] Square V := (TensorProduct.mk ℂ (Scalars V) (Scalars V)).compl₁₂ (lift U) (lift U)
  b - b.flip

/-- Evaluation of the tensor before taking coordinates. -/
theorem pair_apply (U : Universal D.v) (x y : V) :
    pair U x y = lift U x ⊗ₜ[ℂ] lift U y - lift U y ⊗ₜ[ℂ] lift U x := rfl

/-- Each algebraic-linear scalar functional admits an extension on the
auxiliary rational scalar space. -/
def extend (L : V →ₗ[AlgNumbers] ℂ) : Scalars V →ₗ[ℂ] ℂ :=
  (L.restrictScalars ℚ).liftBaseChange ℂ

/-- The extension agrees with the original functional on each rational class. -/
theorem extend_apply (L : V →ₗ[AlgNumbers] ℂ) (x : V) :
    extend L ((1 : ℂ) ⊗ₜ[ℚ] x) = L x := by
  rw [extend,LinearMap.liftBaseChange_one_tmul]
  rfl

/-- Both algebraic-linear tests can be evaluated on one tensor. -/
def evaluation (L R : V →ₗ[AlgNumbers] ℂ) : Square V →ₗ[ℂ] ℂ :=
  TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ (extend L) (extend R))

/-- Evaluation on a generator of the tensor square. -/
theorem evaluation_apply (L R : V →ₗ[AlgNumbers] ℂ) (x y : Scalars V) :
    evaluation L R (x ⊗ₜ[ℂ] y) = extend L x * extend R y := rfl

end OddZeta.V3.Lerch.Alternating
end

#lint+ docBlameThm
