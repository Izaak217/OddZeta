module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientJetMoving
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientJetExact · v3.0.0

Shift windows §4. Recover the normalized class of the eliminating
polynomial from the fixed circle data. The optional top-layer vector
is fixed as soon as the two phases are fixed.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction

open Polynomial Finset

variable {F : Type*} [Field F]

variable [CharZero F] {m h N : ℕ} {a b : F} {χ : Bool → F}

/-- A representative of two prescribed values on the circle. -/
def values (hb : b ^ 2 = -1) (x : Bool → F) : F[X] :=
  interpolate hb 1 (fun i => x i.1)

/-- Evaluation at either prescribed node. -/
theorem values_eval (hb : b ^ 2 = -1) (x : Bool → F) (t : Bool) :
    (values hb x).eval (point b t) = x t := by
  rw [← jet_zero]
  exact congrFun (jets_interpolate hb 1 (fun i => x i.1)) (t, 0)

/-- Divisibility by one circle factor is equivalent to two evaluations. -/
theorem one_dvd (hb : b ^ 2 = -1) (P : F[X]) :
    circle F 1 ∣ P ↔ ∀ t, P.eval (point b t) = 0 := by
  rw [← jets_zero hb]
  constructor
  · intro he t
    rw [← jet_zero]
    exact congrFun he (t, 0)
  · intro he
    funext ⟨t, j⟩
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change jet (point b t) 0 P = 0
    rw [jet_zero, he]

/-- Nonzero values at both nodes give an inverse at every multiplicity. -/
theorem inverse_at_nodes (hb : b ^ 2 = -1) {P : F[X]}
    (hp : ∀ t, P.eval (point b t) ≠ 0) (m : ℕ) : ∃ L, circle F m ∣ L * P - 1 := by
  let A := values hb (fun t => (P.eval (point b t))⁻¹)
  have hd : circle F 1 ∣ A * P - 1 := by
    rw [one_dvd hb]
    intro t
    unfold A
    rw [eval_sub, eval_mul, values_eval, eval_one, inv_mul_cancel₀ (hp t), sub_self]
  obtain ⟨B, he⟩ := hd
  have hc : IsCoprime P (circle F 1) := by
    refine ⟨A, -B, ?_⟩
    rw [neg_mul, mul_comm B, ← he]
    ring
  obtain ⟨L, M, hl⟩ := hc.pow_right (n := m)
  rw [show circle F 1 ^ m = circle F m by rw [circle, pow_one, circle]] at hl
  refine ⟨L, ?_⟩
  rw [← hl, sub_add_cancel_left]
  exact dvd_neg.mpr (dvd_mul_left _ _)

/-- Exact normalized interpolation after substituting the step. -/
theorem liftData_exact (ha : a ^ 2 = -1) (hb : b ^ 2 = -1)
    (hχ : ∀ t, point a t ^ N = χ t) (hh : ∀ t, point a t ^ h = point b t)
    {A W : F[X]} (hw : circle F m ∣ X ^ N * W.comp (X ^ h) - A) :
    circle F m ∣ (h : F) ^ (m - 1) • W - liftData a hb χ m h N A := by
  apply (jets_eq hb _ _ _).mp
  funext ⟨t, j⟩
  have hc : χ t ≠ 0 := hχ t ▸ pow_ne_zero N (point_ne ha t)
  have he := shiftedJet_congr (point_sq ha t) hw j.isLt N
  rw [shiftedJet_comp, hh t, hχ t] at he
  change jet (point b t) j.val _ = jet (point b t) j.val _
  rw [map_smul, smul_eq_mul, jet_liftData _ _ _ _ _ _ _ _ _ j.isLt, ← he,
    mul_assoc (χ t), mul_assoc _ (χ t)⁻¹,
    inv_mul_cancel_left₀ hc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]

/-- The top-layer vector is unchanged by the moving origin and step once
their circle phases are fixed. -/
def fixed (a : F) (hb : b ^ 2 = -1) (χ : Bool → F) (B : F[X]) : F[X] :=
  values hb (fun t => (χ t)⁻¹ * B.eval (point a t))

omit [CharZero F] in
/-- Every jet below the top exponent vanishes on the final layer. -/
theorem shiftedJet_low (ha : a ^ 2 = -1) (N : ℕ) {j : ℕ} (hj : j < m) (B : F[X]) :
    shiftedJet a N j (circle F m * B) = 0 := by
  have hd : circle F m ∣ circle F m * B - 0 := by rw [sub_zero]; exact dvd_mul_right _ _
  rw [shiftedJet_congr ha hd hj, map_zero]

/-- Keeping the optional top weight replaces the inverse class by one
fixed additional line. -/
theorem liftData_full (ha : a ^ 2 = -1) (hb : b ^ 2 = -1)
    (hχ : ∀ t, point a t ^ N = χ t) (hh : ∀ t, point a t ^ h = point b t)
    {A W B : F[X]} {c : F}
    (hw : circle F (m + 1) ∣ X ^ N * W.comp (X ^ h) - (A + C c * (circle F m * B))) :
    circle F (m + 1) ∣ (h : F) ^ m • W -
      (liftData a hb χ (m + 1) h N A + C c * (circle F m * fixed a hb χ B)) := by
  have he := liftData_exact ha hb hχ hh hw
  rw [Nat.add_sub_cancel] at he
  rw [← jets_eq hb] at he ⊢
  rw [he]
  funext ⟨t, j⟩
  change jet (point b t) j.val _ = jet (point b t) j.val _
  rw [map_add, jet_liftData _ _ _ _ _ _ _ _ _ j.isLt, jet_liftData _ _ _ _ _ _ _ _ _ j.isLt,
    C_mul', C_mul', map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_add,
    ← shiftedJet_unshifted]
  by_cases hj : j.val = m
  · rw [hj, shiftedJet_last (point_sq ha t), shiftedJet_last (point_sq hb t)]
    unfold fixed
    rw [values_eval]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    ring
  · have hj' : j.val < m := by omega
    rw [shiftedJet_low (point_sq ha t) _ hj', shiftedJet_low (point_sq hb t) _ hj',
      mul_zero, mul_zero]

end OddZeta.V3.Quotient.Obstruction

#lint+ docBlameThm
