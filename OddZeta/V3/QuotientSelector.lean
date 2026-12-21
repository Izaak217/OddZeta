module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientJetExact
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientSelector · v3.0.0

Uniform quotients §5 and shift windows §4. An eliminating row, after
multiplying by the interior filter, is a short polynomial Q with one
fixed unit class A and an optional top-layer correction B. The same
data handle odd and even orbit lengths.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction

open Polynomial Finset

variable {F : Type*} [Field F]

/-- Two fixed circle classes. The target values at the nodes are opposite
after a common normalization by the top-layer coefficient. -/
structure Source (F : Type*) [Field F] where
  /-- One of the square roots of −1. -/
  a : F
  /-- The circle equation. -/
  sq : a ^ 2 = -1
  /-- Fixed normalized target. -/
  A : F[X]
  /-- Fixed generator of the optional last layer. -/
  B : F[X]
  /-- Nonzero constant in the ratio of the two node profiles. -/
  scale : F
  /-- The ratio is nonzero. -/
  nonzero : scale ≠ 0
  /-- Neither normalization vanishes. -/
  unit : ∀ t, B.eval (point a t) ≠ 0
  /-- At either node the ratio is scale times the node itself. -/
  profile : ∀ t, A.eval (point a t) = scale * point a t * B.eval (point a t)

/-- A short selecting row in the forward variable, with the optional top
correction free. The step h and N=b+1 enter only in the left-hand side. -/
def Selects (D : Source F) (s N h : ℕ) (P : F[X]) : Prop :=
  ∃ Q : F[X], Q.natDegree ≤ s ∧ ∃ c : F, circle F s ∣
    X ^ N * (P * Q).comp (X ^ h) - (D.A + C c * (circle F (s - 1) * D.B))

variable {D : Source F} {s N h : ℕ} {P : F[X]} {b : F} {χ : Bool → F}

/-- The target is a unit on the circle. -/
theorem Source.target (D : Source F) (t : Bool) : D.A.eval (point D.a t) ≠ 0 := by
  rw [D.profile]
  exact mul_ne_zero (mul_ne_zero D.nonzero (point_ne D.sq t)) (D.unit t)

/-- Discarding the top layer gives the uncorrected target exactly. -/
theorem Selects.lower (he : Selects D s N h P) :
    ∃ Q : F[X], Q.natDegree ≤ s ∧
      circle F (s - 1) ∣ X ^ N * (P * Q).comp (X ^ h) - D.A := by
  obtain ⟨Q, hq, c, hd⟩ := he
  refine ⟨Q, hq, ?_⟩
  have hdiv : circle F (s - 1) ∣ circle F s := pow_dvd_pow _ (Nat.sub_le _ _)
  have H := dvd_add (hdiv.trans hd) (dvd_mul_of_dvd_right
    (dvd_mul_right (circle F (s - 1)) D.B) (C c))
  rwa [← sub_sub, sub_add_cancel] at H

variable [CharZero F]

/-- Odd-orbit input for coefficient separation, derived from a selecting row. -/
theorem Selects.odd_data (he : Selects D s N h P) (hs : 4 ≤ s) (hh : 0 < h)
    (hb : b ^ 2 = -1) (hχ : ∀ t, point D.a t ^ N = χ t)
    (hstep : ∀ t, point D.a t ^ h = point b t) :
    let U := liftData D.a hb χ (s - 1) h N D.A
    (∃ L, circle F (s - 1) ∣ L * U - 1) ∧
      ∃ Q : F[X], Q.natDegree ≤ s ∧ circle F (s - 1) ∣ P * Q - U := by
  intro U
  constructor
  · apply inverse_at_nodes hb
    intro t
    unfold U
    rw [liftData_eval _ _ _ (by omega) _ _ _ _, ← hχ]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hh.ne'))
      (inv_ne_zero (pow_ne_zero N (point_ne D.sq t)))) (D.target t)
  · obtain ⟨Q, hq, hd⟩ := he.lower
    refine ⟨(h : F) ^ (s - 1 - 1) • Q, (natDegree_smul_le _ _).trans hq, ?_⟩
    rw [mul_smul_comm]
    exact liftData_exact D.sq hb hχ hstep hd

/-- The two profiles on the last layer remain distinct after undoing any
positive step and origin. -/
theorem Source.profiles (D : Source F) (hs : 4 ≤ s) (hh : 0 < h)
    (hb : b ^ 2 = -1) (hχ : ∀ t, point D.a t ^ N = χ t) :
    let U := liftData D.a hb χ s h N D.A
    let B := fixed D.a hb χ D.B
    ∃ L : F[X], ∃ c : F, circle F 1 ∣ L * U - X ∧ circle F 1 ∣ L * B - C c := by
  intro U B
  let z := (h : F) ^ (s - 1) * D.scale * (D.a / b)
  have hz : z ≠ 0 := mul_ne_zero (mul_ne_zero
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr hh.ne')) D.nonzero)
      (div_ne_zero (root_ne D.sq) (root_ne hb))
  have hB : ∀ t, B.eval (point b t) ≠ 0 := by
    intro t
    unfold B fixed
    rw [values_eval, ← hχ]
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ (point_ne D.sq t))) (D.unit t)
  have hU : ∀ t, U.eval (point b t) = z * B.eval (point b t) * point b t := by
    intro t
    have ht : point D.a t = (D.a / b) * point b t := by
      cases t <;> simp [point, div_mul_cancel₀ _ (root_ne hb)]
    unfold U B fixed z
    rw [liftData_eval _ _ _ (by omega), values_eval, D.profile, ht]
    ring
  refine ⟨values hb (fun t => (z * B.eval (point b t))⁻¹), z⁻¹, ?_, ?_⟩
  · rw [one_dvd hb]
    intro t
    rw [eval_sub, eval_mul, eval_X, values_eval, hU t,
      inv_mul_cancel_left₀ (mul_ne_zero hz (hB t)), sub_self]
  · rw [one_dvd hb]
    intro t
    rw [eval_sub, eval_mul, eval_C, values_eval, mul_inv, mul_assoc,
      inv_mul_cancel₀ (hB t), mul_one, sub_self]

/-- Even-orbit input for coefficient separation. The filter is scalar
on the last layer, so its nonzero value absorbs the free top coefficient. -/
theorem Selects.even_data (he : Selects D s N h P) (hs : 4 ≤ s) (hh : 0 < h)
    (hb : b ^ 2 = -1) (hχ : ∀ t, point D.a t ^ N = χ t)
    (hstep : ∀ t, point D.a t ^ h = point b t) {e : F} (hne : e ≠ 0)
    (hP : circle F 1 ∣ P - C e) :
    let U := liftData D.a hb χ s h N D.A
    let B := fixed D.a hb χ D.B
    (∃ L : F[X], ∃ a : F, circle F 1 ∣ L * U - X ∧ circle F 1 ∣ L * B - C a) ∧
      ∃ Q ∈ short s (circle F s) (circle F (s - 1) * B), circle F s ∣ P * Q - U := by
  intro U B
  refine ⟨D.profiles hs hh hb hχ, ?_⟩
  obtain ⟨Q, hq, c, hd⟩ := he
  let V := circle F (s - 1) * B
  let A := (h : F) ^ (s - 1) • Q
  refine ⟨A - C (c/e) * V, ⟨A, -(c/e), (natDegree_smul_le _ _).trans hq, ?_⟩, ?_⟩
  · rw [map_neg, neg_mul, ← sub_eq_add_neg]
    rw [sub_self]
    exact dvd_zero _
  have hd' : circle F s ∣ P * A - (U + C c * V) := by
    have hs' : s - 1 + 1 = s := Nat.sub_add_cancel (by omega)
    have hwa : circle F (s - 1 + 1) ∣ X ^ N * (P * Q).comp (X ^ h) -
        (D.A + C c * (circle F (s - 1) * D.B)) := by rwa [hs']
    have hv := liftData_full D.sq hb hχ hstep hwa
    rw [hs'] at hv
    unfold A
    rw [mul_smul_comm]
    exact hv
  have hv : circle F s ∣ (P - C e) * V := by
    unfold V
    rw [← mul_assoc, mul_comm (P - C e)]
    apply dvd_mul_of_dvd_left
    have hfac : circle F s = circle F (s - 1) * circle F 1 := by
      rw [circle, circle, circle, ← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hfac]
    exact mul_dvd_mul_left _ hP
  have hc : C (c / e) * C e = C c := by rw [← map_mul, div_mul_cancel₀ _ hne]
  rw [show P * (A - C (c / e) * V) - U =
      P * A - (U + C c * V) - C (c / e) * ((P - C e) * V) by
        rw [← hc]
        ring]
  exact dvd_sub hd' (dvd_mul_of_dvd_right hv _)

end OddZeta.V3.Quotient.Obstruction

#lint+ docBlameThm
