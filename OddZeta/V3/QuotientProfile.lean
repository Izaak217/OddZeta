module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientTurn
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientProfile · v3.0.0

Translate the polynomial input instead of changing the observation index.
Across the origins 4k, 4k+1, 4k+2 the first beta moment tests entire
families of lower moments by ordinary polynomial interpolation.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Origins

open Polynomial Finset

variable {m : ℕ}

/-- Highest moment under an origin shift, as a polynomial in the shift. -/
def profile (m : ℕ) (t : Fin 2) (P : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ range (m+1),
    C ((m.choose k : ℂ) * moment 2 t.val k (-1) P) * X^(m-k)

/-- The coefficient at the complementary power is a nonzero rational
multiple of the corresponding Euler moment. -/
theorem profile_coeff (t : Fin 2) (P : ℂ[X]) {k : ℕ} (hk : k ≤ m) :
    (profile m t P).coeff (m-k) = (m.choose k : ℂ) * moment 2 t.val k (-1) P := by
  rw [profile, finsetSum_coeff, sum_eq_single_of_mem k (mem_range.mpr (by omega))]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
  intro j hj hne
  have := mem_range.mp hj
  rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]

/-- The polynomial degree is at most the moment order. -/
theorem profile_degree (m : ℕ) (t : Fin 2) (P : ℂ[X]) :
    (profile m t P).natDegree ≤ m := by
  apply natDegree_sum_le_of_forall_le
  exact fun i _ => (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

/-- A monomial contributes just its signed residue times an integer power. -/
theorem moment_term (k n : ℕ) (t : Fin 2) (a : ℂ) :
    moment 2 t.val k (-1) (C a * X^n) =
      ((n : ℂ)+1)^k * selectResidue 2 t.val (-1) (C a * X^n) :=
  vector_monomial t (⟨k,Nat.lt_succ_self _⟩ : Fin (k+1)) n a

/-- Exact translation of the entire highest moment. -/
theorem profile_eval (m b : ℕ) (t : Fin 2) (P : ℂ[X]) :
    phase ℂ b t * moment 2 (turn b t).val m (-1) (X^b * P) =
      (profile m t P).eval (b : ℂ) := by
  rw [profile, eval_finsetSum]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [mul_add, map_add, mul_add, hP, hQ, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [map_add, mul_add, add_mul]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_add, moment_term,
      mul_left_comm, phase_select, Nat.cast_add, show (b:ℂ)+n+1 = ((n:ℂ)+1)+b by ring,
      add_pow, sum_mul]
    apply sum_congr rfl
    intro k _
    rw [moment_term]
    ring

/-- A shift by 4i or 4i+2 preserves the first residue, with opposite signs. -/
theorem even_origin {b : ℕ} (hb : b%2 = 0) (t : Fin 2) (P : ℂ[X]) :
    (-1 : ℂ)^(b/2) * moment 2 t.val m (-1) (X^b * P) =
      (profile m t P).eval (b : ℂ) := by
  simpa only [phase, turn, hb, ite_true, true_or, mul_one] using profile_eval m b t P

/-- The degree-zero moment of either residue has the same sign law. -/
theorem zero_origin {b : ℕ} (hb : b%2 = 0) (t : Fin 2) (P : ℂ[X]) :
    (-1 : ℂ)^(b/2) * moment 2 t.val 0 (-1) (X^b * P) =
      moment 2 t.val 0 (-1) P := by
  simpa [profile] using even_origin (m := 0) hb t P

/-- Interpolation on a fixed class of origins recovers every lower moment. -/
theorem profile_vanish (r : ℕ) (t : Fin 2) (P : ℂ[X])
    (h : ∀ i : Fin (m+1), (profile m t P).eval (↑(4*i.val+r : ℕ) : ℂ) = 0) :
    ∀ k ≤ m, moment 2 t.val k (-1) P = 0 := by
  have hp : profile m t P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ _ h
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le (profile_degree m t P)
    intro i j he
    have he' : 4*i.val+r = 4*j.val+r := Nat.cast_injective (R := ℂ) he
    exact Fin.ext (by omega)
  intro k hk
  have h₀ := profile_coeff t P hk
  rw [hp, coeff_zero] at h₀
  exact (mul_eq_zero.mp h₀.symm).resolve_left
    (Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne')


end OddZeta.V3.Quotient.Window.Origins

#lint+ docBlameThm
