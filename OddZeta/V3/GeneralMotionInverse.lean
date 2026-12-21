module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionOver
public import OddZeta.V3.GeneralMotionAdjugate

/-! # Forward projections suffice for the sign argument · v3.0.0

Apply the homogenized test to the adjugate of the old left
multiplication representation. At the old identity its denominator
is one. This works for any finite-dimensional old algebra.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

open Module

variable {Γ K A V X Z : Type} [Group Γ] [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [AddCommGroup X] [Module K X]
    [AddCommGroup Z] [Module K Z]

namespace OverAt

open Algebra

variable {I : Type} [Fintype I] [DecidableEq I] (b : Basis I K A)

/-- Apply an old endomorphism matrix to the unit of the algebra. -/
def decode : Matrix I I K →ₗ[K] A where
  toFun M := Matrix.toLin b b M 1
  map_add' M N := by rw [map_add,LinearMap.add_apply]
  map_smul' a M := by rw [map_smul,LinearMap.smul_apply,RingHom.id_apply]

/-- Left multiplication is recovered by application to one. -/
theorem decode_mul (a : A) : decode b (leftMulMatrix b a) = a := by
  change Matrix.toLin b b (leftMulMatrix b a) 1 = a
  rw [leftMulMatrix_apply,Matrix.toLin_toMatrix]
  exact mul_one _

/-- Clear a right inverse by multiplying by the determinant. -/
theorem cleared (a c : A) (h : a*c = 1) :
    decode b (leftMulMatrix b a).adjugate = (leftMulMatrix b a).det • c := by
  have he := congrArg (fun M => M * leftMulMatrix b c)
    (Matrix.adjugate_mul (leftMulMatrix b a))
  rw [mul_assoc,← map_mul,h,map_one,mul_one,smul_mul_assoc,one_mul] at he
  rw [he,map_smul,decode_mul]

/-- The forward-only test at minus one implies the inverse-entry test. -/
theorem sign [FiniteDimensional K A] {σ : Γ →* A} {ρ : Γ →* End K V}
    (h : OverAt σ ρ (-1)) : SignOver σ ρ := by
  let c := finBasis K A
  have hp := PolynomialMap.linear (leftMulMatrix c).toLinearMap
  refine h.clear hp.det (hp.adjugate.map (decode c)) ?_ (cleared c)
  change (leftMulMatrix c 1).det = 1
  rw [map_one,Matrix.det_one]

end OverAt
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
