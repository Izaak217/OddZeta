module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticBracket

/-! # The Lie algebra tested on actual elements · v3.0.0

Polynomial relations on the original group suffice for closure under
linear combinations and brackets. No surjectivity of the differential
of an algebraic group homomorphism is required.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Polynomial
open GeneralMotion (Regular PolynomialMap)
open Compact (Tangent first_coeff)

variable {K A : Type} [Field K] [Ring A] [Algebra K A]

variable [CharZero K] {G : Type} [Group G] {r : G →* A} {v w : A}

namespace diff

omit [CharZero K] in
/-- An identity on the group is preserved by left translation along
any tangent, at every group element. -/
theorem vanishes (hv : Tangent K r v) {f : A → K} (hf : Regular f)
    (hz : ∀ g, f (r g) = 0) (g : G) : diff v f (r g) = 0 := by
  obtain ⟨p,hp,he⟩ := restriction v hf (r g)
  let R := (LinearMap.mul K A).flip (r g)
  rw [he]
  apply hv _ ((PolynomialMap.linear R).pull hf) _ _ hp
  intro s
  change f (r s * r g) = 0
  rw [← map_mul,hz]

/-- The tangent condition may be tested by translated derivatives
at the identity element alone. -/
theorem test_iff : Tangent K r v ↔
    ∀ f : A → K, Regular f → (∀ g, f (r g) = 0) → diff v f 1 = 0 := by
  constructor
  · intro hv f hf hz
    simpa only [map_one] using vanishes hv hf hz 1
  · intro h f hf hz p hp
    rw [← compute v hf 1 p (fun t => by rw [mul_one,hp])]
    exact h f hf hz

/-- The zero direction is always tangent. -/
theorem origin : Tangent K r 0 := by
  refine test_iff.mpr (fun f hf _ => ?_)
  rw [compute 0 hf 1 (C (f 1)) (fun t => by rw [smul_zero,add_zero,mul_one,eval_C]),
    coeff_C_succ]

/-- Tangent vectors are closed under scaled addition. -/
theorem axpy (hv : Tangent K r v) (hw : Tangent K r w) (a : K) :
    Tangent K r (v+a • w) := by
  refine test_iff.mpr (fun f hf hz => ?_)
  rw [combine hf,test_iff.mp hv _ hf hz,test_iff.mp hw _ hf hz,mul_zero,add_zero]

/-- Matrix commutators preserve the tangent condition. -/
theorem commutator (hv : Tangent K r v) (hw : Tangent K r w) :
    Tangent K r (v*w-w*v) := by
  refine test_iff.mpr (fun f hf hz => ?_)
  rw [bracket hf,test_iff.mp hw _ (regular v hf) (vanishes hv hf hz),
    test_iff.mp hv _ (regular w hf) (vanishes hw hf hz),sub_zero]

end diff

/-- The tangent space in an arbitrary associative coefficient algebra. -/
def tangents (K : Type) [Field K] [CharZero K] [Algebra K A] (r : G →* A) : Submodule K A where
  carrier := {v | Tangent K r v}
  zero_mem' := diff.origin
  add_mem' hv hw := by simpa only [Set.mem_ofPred_eq,one_smul] using diff.axpy hv hw (1:K)
  smul_mem' a _ hw := by simpa only [Set.mem_ofPred_eq,zero_add] using diff.axpy diff.origin hw a
end OddZeta.V3.Symplectic

#lint+ docBlameThm
