module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientDual
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientBeta · v3.0.0

The first-beta functional on the top layer. Its representing polynomial
is congruent to (−2)^m m! X modulo X²+1, with m=s−1. This determines
the nonzero opposite values at the two nodes without a residue formula.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction

open Polynomial Finset

variable {F : Type*} [Field F]

/-- At order zero, shifting an even exponent by one selects the odd coordinate. -/
theorem beta_zero (P : F[X]) :
    moment 2 0 0 (-1) P = top (circle F 1) (X * P) := by
  rw [← eta_zero]
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [map_add, hp, hq, mul_add, map_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_succ']
    simp only [moment, LinearMap.comp_apply, pow_zero, one_apply_eq_self, select_monomial]
    by_cases he : n % 2 = 0
    · rw [ite_eq_left he, ite_eq_left (by omega : (n+1) % 2 = 1), show (n+1) / 2 = n / 2 by omega]
    rw [ite_eq_right he, ite_eq_right (by omega : (n+1) % 2 ≠ 1)]

/-- Highest beta coordinate on the last circle layer. -/
theorem beta_last (m : ℕ) (P : F[X]) :
    moment 2 0 m (-1) (circle F m * P) =
      (-2 : F) ^ m * (m.factorial : F) * moment 2 0 0 (-1) P := by
  induction m generalizing P with
  | zero => simp [circle]
  | succ m ih =>
    let J : F[X] := X ^ 2 - C (-1)
    have he : euler F (circle F (m+1) * P) = circle F m *
        (C ((m+1 : ℕ) : F) * (X * derivative J) * P + J * euler F P) := by
      change derivative (X * (J ^ (m+1) * P)) = J ^ m * (_ + J * derivative (X * P))
      rw [mul_left_comm X, derivative_mul, derivative_pow, Nat.add_sub_cancel, pow_succ]
      ring
    have hd : X * derivative J = C (2 : F) * X ^ 2 := by
      unfold J
      rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow, mul_left_comm,
        ← pow_succ']
      norm_num
    have hz : circle F 1 ∣
        (C ((m+1 : ℕ) : F) * (X * derivative J) * P + J * euler F P) -
          C (((m+1 : ℕ) : F) * (-2)) * P := by
      rw [hd, map_mul, show circle F 1 = J by rw [circle, pow_one]]
      refine ⟨C ((m+1 : ℕ) : F) * C 2 * P + euler F P, ?_⟩
      unfold J
      rw [map_neg, map_neg, map_one]
      ring
    have hn (Q : F[X]) : moment 2 0 (m+1) (-1) Q = moment 2 0 m (-1) (euler F Q) := by
      rw [moment, pow_succ]
      rfl
    rw [hn, he, ih, moment_congr (by decide : 0 < 2) (by decide : 0 < 1) hz,
      C_mul', map_smul, smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    ring

/-- A fixed representative for first beta, with its normalization at both
nodes. This choice is independent of origin and step. -/
theorem beta_representative (F : Type*) [Field F] (m : ℕ) :
    ∃ A : F[X],
      (∀ P, top (circle F (m+1)) (A * P) = moment 2 0 m (-1) P) ∧
      circle F 1 ∣ A - C ((-2 : F) ^ m * m.factorial) * X := by
  obtain ⟨A, ha⟩ := dual_exists (circle_monic (F := F) (m+1))
    (by rw [circle_degree]; omega) (moment 2 0 m (-1)) (fun P hp => by
      have hdiv : (X ^ 2 - C (-1 : F)) ^ (m+1) ∣ P - 0 := by rwa [sub_zero]
      rw [moment_congr (by decide : 0 < 2) (Nat.lt_succ_self _) hdiv, map_zero])
  refine ⟨A, ha, (top_duality (circle_monic 1) (by rw [circle_degree]; omega)).mp ?_⟩
  intro P
  rw [← top_layer m, mul_left_comm, ha, beta_last, beta_zero, mul_assoc (C _)]
  change _ = topLinear (circle F 1) (C ((-2 : F) ^ m * m.factorial) * (X * P))
  rw [C_mul', map_smul, smul_eq_mul]
  rfl

end OddZeta.V3.Quotient.Obstruction

#lint+ docBlameThm
