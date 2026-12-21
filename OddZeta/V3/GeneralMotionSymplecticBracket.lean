module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticDiff
import Mathlib.Tactic.Ring

/-! # Linear structure and commutators of translated derivatives · v3.0.0

Two successive left translations act in reverse order on functions.
Their commutator picks out the usual noncommutative bracket on points.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Polynomial
open GeneralMotion (Regular PolynomialMap)
open Compact (Tangent first_coeff)

variable {K A : Type} [Field K] [Ring A] [Algebra K A]

namespace diff

variable [CharZero K] {f : A → K}

/-- The direction enters linearly. -/
theorem combine (hf : Regular f) (x v w : A) (c : K) :
    diff (v+c • w) f x = diff v f x + c * diff w f x := by
  induction hf with
  | const a => simp only [const,mul_zero,add_zero]
  | linear l =>
    simp only [linear,add_mul,smul_mul_assoc,map_add,map_smul,smul_eq_mul]
  | add hf hg ih ik =>
    simp only [add _ hf hg,ih,ik]
    ring
  | mul hf hg ih ik =>
    simp only [mul _ hf hg,ih,ik]
    ring

/-- Commuting two translated first derivatives gives the infinitesimal
action of the matrix commutator. -/
theorem bracket (hf : Regular f) (x v w : A) :
    diff (v*w-w*v) f x = diff w (diff v f) x - diff v (diff w f) x := by
  induction hf with
  | const a => simp only [const,sub_zero]
  | linear l =>
    rw [linear,linear,linear]
    have hl (a b : A) : diff a (fun y => l (b*y)) x = l (b*(a*x)) :=
      congrFun (linear a (l.comp (LinearMap.mul K A b))) x
    rw [hl,hl]
    simp only [sub_mul,map_sub,mul_assoc]
  | add hf hg ih ik =>
    rw [add _ hf hg,add _ hf hg,add _ hf hg,add _ (regular v hf) (regular v hg),
      add _ (regular w hf) (regular w hg)]
    simp only [ih,ik]
    ring
  | mul hf hg ih ik =>
    rw [mul _ hf hg,mul _ hf hg,mul _ hf hg]
    rw [add _ ((regular v hf).mul hg) (hf.mul (regular v hg)),
      add _ ((regular w hf).mul hg) (hf.mul (regular w hg))]
    rw [mul _ (regular v hf) hg,mul _ hf (regular v hg),
      mul _ (regular w hf) hg,mul _ hf (regular w hg)]
    simp only [ih,ik]
    ring

end diff
end OddZeta.V3.Symplectic

#lint+ docBlameThm
