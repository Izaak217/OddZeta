module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionStep
public import OddZeta.V3.BetaMotionPowers
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! # Polynomial interpolation above the old identity · v3.0.0

A single allowed translation supplies its complete scalar line,
including the quadratic correction in the central coordinates.
This argument is internal to the joint orbit and works without
lifting rational points from an image of algebraic groups.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

open Beta (Curve bin bin_curve bin_nat)
open Elliptic (ScalarCurve)

variable {Γ K A X Z : Type} [Field K] [Ring A] [Algebra K A]
    [AddCommGroup X] [Module K X] [AddCommGroup Z] [Module K Z]

/-- The simultaneous curve on a pair of vector spaces. -/
theorem curve_prod {x : K → X} {z : K → Z} (hx : Curve K x) (hz : Curve K z) :
    Curve K (fun t => (x t,z t)) := by
  have h := (hx.map (LinearMap.inl K X Z)).add (hz.map (LinearMap.inr K X Z))
  simpa using h

/-- Translation on the right-variable orbit with all coefficient readings fixed. -/
def Translation (B : X →ₗ[K] X →ₗ[K] Z) (u : Γ → Point A X Z) (v : X) (w : Z) : Prop :=
  Allowed K u ((Step.translation v w).act B)

namespace Translation

variable {B : X →ₗ[K] X →ₗ[K] Z} {u : Γ → Point A X Z} {v y : X} {w z : Z}

/-- The identity translation. -/
theorem zero : Translation B u 0 0 := by
  intro f _ hf g
  simpa [Step.act,Step.translation] using hf g

/-- Product with its prescribed cross term. -/
theorem mul (h : Translation B u v w) (k : Translation B u y z) :
    Translation B u (v+y) (w+z+B v y) := by
  have he := Step.after_allowed B (Step.translation v w) (Step.translation y z)
    (Step.translation_sim B _ _) h k
  simpa only [Step.after,Step.translation,one_mul,one_smul,one_apply_eq_self,Translation] using he

/-- The central correction after a natural number of iterations. -/
theorem pow (h : Translation B u v w) (n : ℕ) :
    Translation B u (n • v) (n • w + n.choose 2 • B v v) := by
  induction n with
  | zero => simpa only [zero_smul,Nat.choose_zero_succ,add_zero] using
      (zero (B := B) (u := u))
  | succ n ih =>
    have he : (n+1) • w + (n+1).choose 2 • B v v =
        (n • w + n.choose 2 • B v v)+w+B (n • v) v := by
      rw [Nat.choose_succ_succ n 1,Nat.choose_one_right,add_smul n (n.choose 2),succ_nsmul,
        map_nsmul,LinearMap.smul_apply]
      abel
    rw [he,succ_nsmul]
    exact ih.mul h

variable [CharZero K]

/-- The scalar interpolation of this upper-unipotent motion. -/
theorem scale (h : Translation B u v w) (a : K) :
    Translation B u (a • v) (a • w + bin 2 a • B v v) := by
  intro f hf hz g
  let p := u g
  have hv : Curve K (fun t : K => t • v) := .smul ScalarCurve.param (.const _)
  have hw : Curve K (fun t : K => t • w + bin 2 t • B v v) :=
    (Curve.smul ScalarCurve.param (.const _)).add (.smul (bin_curve 2) (.const _))
  have hc : Curve K (fun t : K =>
      (Step.translation (t • v) (t • w + bin 2 t • B v v)).act B p) :=
    curve_prod (.const ((1 : A)*p.1)) (curve_prod (hv.add (.const p.2.1))
      ((hw.add (.const ((1 : K) • p.2.2))).add (hv.pair (.const p.2.1) B)))
  apply (hf.curve hc).on_multiples one_ne_zero _ a
  intro n
  rw [mul_one,bin_nat,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,
    Nat.cast_smul_eq_nsmul]
  exact h.pow n f hf hz g

/-- The inverse is the parameter minus one. -/
theorem inverse (h : Translation B u v w) : Translation B u (-v) (-w+B v v) := by
  have hb : bin 2 (-1 : K) = 1 := by
    rw [bin,descPochhammer_succ_eval 1,descPochhammer_one,Polynomial.eval_X]
    norm_num [Nat.factorial]
  simpa only [neg_one_smul,hb,one_smul] using h.scale (-1)

/-- Two lifts of the same compact displacement differ by a pure center. -/
theorem difference (h : Translation B u v w) (k : Translation B u v z) :
    Translation B u 0 (w-z) := by
  have he := h.mul k.inverse
  rw [add_neg_cancel,map_neg] at he
  convert he using 1
  abel

/-- The central commutator is the alternating part of the cross term. -/
theorem bracket (h : Translation B u v w) (k : Translation B u y z) :
    Translation B u 0 (B v y-B y v) := by
  have he := k.mul h
  rw [add_comm y v] at he
  have hd := (h.mul k).difference he
  convert hd using 1
  abel

end Translation
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
