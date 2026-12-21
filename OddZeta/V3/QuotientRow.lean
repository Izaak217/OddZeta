module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientShort
public import OddZeta.V3.QuotientMoments
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientRow · v3.0.0

Short rows in original coefficient coordinates. Forward weights are
reflected in the *specified* degree, so initial or final zero entries
do not silently shorten the observation window.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction

open Polynomial Finset

variable {F : Type*} [Field F]

/-- The two functional identities for a normalized extraction of the first
beta value. The free coefficient at eta(s) accommodates the original harmonic. -/
def Extracts (H U T : ℂ[X]) (s n b h : ℕ) : Prop :=
  ∃ w : Fin (n + 1) → ℂ, ∃ c : ℂ,
    (∀ P : ℂ[X], ∑ j : Fin (n + 1), w j * residual (circle ℂ s) (U * P)
          (b + j.val * h) =
        moment 2 0 (s - 1) (-1) P + c * moment 2 1 0 (-1) P) ∧
    (∀ P : ℂ[X], ∑ j : Fin (n + 1), w j * residual H (T * P) (b + j.val * h) = 0)

variable {n s h b : ℕ} {D : F[X]}

/-- Forward weight polynomial, including zero coefficients at the extremities. -/
def row (w : Fin (n + 1) → F) : F[X] := ∑ i, C (w i) * X ^ i.val

/-- Backward weights with the original span preserved. -/
def backward (w : Fin (n + 1) → F) : F[X] := ∑ i, C (w i) * X ^ (n - i.val)

/-- The span of the reflected row is at most the original span. -/
theorem backward_bound (w : Fin (n + 1) → F) : (backward w).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_mul_le.trans
  rw [natDegree_C, natDegree_X_pow, zero_add]
  exact Nat.sub_le _ _

/-- Reflection in n is exact even with leading or trailing zero weights. -/
theorem reflect_backward (w : Fin (n + 1) → F) : (backward w).reflect n = row w := by
  let L : F[X] →+ F[X] := ⟨⟨reflect n, reflect_zero⟩, fun _ _ => reflect_add _ _ n⟩
  change L (∑ i, C (w i) * X ^ (n - i.val)) = _
  rw [map_sum, row]
  apply sum_congr rfl
  intro i _
  change reflect n (C (w i) * X ^ (n - i.val)) = _
  rw [reflect_C_mul_X_pow, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self (by omega)]

/-- Move all samples to the common right endpoint of the window. -/
theorem backward_residual (hD : D.Monic) (h0 : D.coeff 0 ≠ 0) (hd : 0 < D.natDegree)
    (w : Fin (n + 1) → F) (P : F[X]) (b h : ℕ) :
    (∑ j, w j * residual D P (b + j.val * h)) =
      residual D ((backward w).comp (X ^ h) * P) (b + n * h) := by
  change _ = residualLinear D _ _
  rw [backward, Polynomial.sum_comp, sum_mul, map_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_comp, C_comp, X_pow_comp, mul_assoc, C_mul', map_smul, smul_eq_mul,
    ← pow_mul, Nat.mul_comm h]
  have he : b + n * h = b + i.val * h + (n - i.val) * h := by
    rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]
  rw [he]
  exact congrArg (w i * ·) (residual_delay hD h0 hd P _ _).symm

/-- Top coefficient of a remainder as a linear functional. -/
def topLinear (D : F[X]) : F[X] →ₗ[F] F where
  toFun := top D
  map_add' P Q := by rw [top, add_modByMonic, coeff_add]; rfl
  map_smul' a P := by rw [top, smul_modByMonic, AddMonoidAlgebra.coeff_smul_apply]; rfl

/-- Power evaluation of the forward row in the top pairing. -/
theorem row_residual (hD : D.Monic) (h0 : D.coeff 0 ≠ 0) (hd : 0 < D.natDegree)
    {T : F[X]} (ht : D ∣ X * T - 1) (w : Fin (n + 1) → F) (U P : F[X]) (b h : ℕ) :
    (∑ j, w j * residual D (U * P) (b + j.val * h)) =
      top D (T ^ (b+1) * (row w).comp (T ^ h) * U * P) := by
  change _ = topLinear D _
  rw [row, Polynomial.sum_comp, mul_sum, sum_mul, sum_mul, map_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_comp, C_comp, X_pow_comp, mul_left_comm _ (C (w i)), mul_assoc (C (w i)),
    mul_assoc (C (w i)), C_mul', map_smul, smul_eq_mul, ← pow_mul, ← pow_add,
    Nat.mul_comm h, show b + 1 + i.val * h = b + i.val * h + 1 by omega,
    mul_assoc, residual_top hD h0 hd ht]
  rfl

/-- The top pairing separates all classes on the left. -/
theorem top_duality (hD : D.Monic) (hd : 0 < D.natDegree) {A B : F[X]} :
    (∀ P, top D (A * P) = top D (B * P)) ↔ D ∣ A - B := by
  constructor
  · intro he
    by_contra hne
    obtain ⟨k, _, hk⟩ := top_separates hD hd hne
    apply hk
    change topLinear D _ = _
    rw [mul_comm, sub_mul, map_sub, sub_eq_zero]
    exact he _
  · intro hp P
    have hl := modByMonic_eq_of_dvd_sub hD (show D ∣ A * P - B * P by
      rw [← sub_mul]; exact dvd_mul_of_dvd_left hp P)
    rw [top, top, hl]

end OddZeta.V3.Quotient.Obstruction

#lint+ docBlameThm
