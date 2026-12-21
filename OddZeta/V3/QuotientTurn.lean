module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientMoments
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientTurn · v3.0.0

Circle translation in rational coordinates. Powers of X⁻¹ act by a
signed permutation on the two residue classes and by a binomial shift
on the Euler moments. This is the finite algebraic action behind both
the tailored and the uniform window.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window

open Polynomial Finset

variable {F : Type*} [Field F]

variable {s : ℕ}

/-- The circle coordinate indices, with weight s−j in slot (t,j). -/
abbrev Coord (s : ℕ) := Fin 2 × Fin s

/-- Residue class seen after translation through N positions. -/
def turn (N : ℕ) (t : Fin 2) : Fin 2 :=
  if N % 2 = 0 then t else t + 1

/-- The sign of that translated coordinate. -/
def phase (F : Type*) [Field F] (N : ℕ) (t : Fin 2) : F :=
  (-1 : F) ^ (N / 2) * (if N % 2 = 0 ∨ t.val = 0 then 1 else -1)

/-- The binomial translation coefficient from input degree k to row j. -/
def bin (F : Type*) [Field F] (N j k : ℕ) : F :=
  (j.choose k : F) * (-(N : F)) ^ (j-k)

/-- Exact translation operator on the circle data. -/
def move (s N : ℕ) : (Coord s → F) →ₗ[F] (Coord s → F) :=
  LinearMap.pi fun i =>
    phase F N i.1 • ∑ k : Fin s, bin F N i.2.val k.val • LinearMap.proj (turn N i.1, k)

/-- Entry formula for the translation matrix. -/
theorem move_apply (N : ℕ) (v : Coord s → F) (t : Fin 2) (j : Fin s) :
    move s N v (t,j) =
      phase F N t * ∑ k : Fin s, bin F N j.val k.val * v (turn N t, k) := by
  simp only [move, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.proj_apply, smul_eq_mul]

/-- The translated signs undo the parity change on every monomial. -/
theorem phase_select (n N : ℕ) (t : Fin 2) (c : F) :
    phase F N t * selectResidue 2 (turn N t).val (-1) (C c * X ^ (N+n)) =
      selectResidue 2 t.val (-1) (C c * X ^ n) := by
  rw [select_monomial, select_monomial]
  by_cases hN : N % 2 = 0
  · rw [phase, turn, ite_eq_left hN, ite_eq_left (Or.inl hN), mul_one,
      show (N+n) % 2 = n % 2 by omega, show (N+n) / 2 = N/2 + n/2 by omega, pow_add]
    split
    · rw [← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    · simp
  · rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl
    · have he : (turn N 0).val = 1 := by rw [turn, ite_eq_right hN]; rfl
      rw [he, phase, Fin.val_zero, ite_eq_left (by omega : N % 2 = 0 ∨ (0 : ℕ) = 0), mul_one]
      by_cases hn : n % 2 = 0
      · rw [ite_eq_left (by omega : (N+n) % 2 = 1), ite_eq_left hn,
          show (N+n)/2 = N/2 + n/2 by omega, pow_add, ← mul_assoc, ← mul_assoc,
          ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      · rw [ite_eq_right (by omega : (N+n) % 2 ≠ 1), ite_eq_right hn, zero_mul, mul_zero]
    · have he : (turn N 1).val = 0 := by rw [turn, ite_eq_right hN]; rfl
      rw [he, phase, show (1 : Fin 2).val = 1 by rfl, ite_eq_right (by omega : ¬(N % 2 = 0 ∨ 1 = 0))]
      by_cases hn : n % 2 = 1
      · rw [ite_eq_left (by omega : (N+n) % 2 = 0), ite_eq_left hn,
          show (N+n)/2 = N/2 + n/2 + 1 by omega, pow_succ, pow_add]
        have hz : ((-1 : F) ^ (N/2)) ^ 2 = 1 := by
          rw [← pow_mul, Nat.mul_comm, pow_mul, neg_one_sq, one_pow]
        calc
          _ = ((-1 : F) ^ (N/2)) ^ 2 * ((-1 : F) ^ (n/2) * c) := by ring
          _ = _ := by rw [hz, one_mul]
      · rw [ite_eq_right (by omega : (N+n) % 2 ≠ 0), ite_eq_right hn, zero_mul, mul_zero]

/-- Binomial translation of a power at all Euler levels in the chosen range. -/
theorem bin_sum (N : ℕ) (j : Fin s) (z : F) :
    ∑ k : Fin s, bin F N j.val k.val * z ^ k.val = (z - N) ^ j.val := by
  simp only [bin]
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    (j.val.choose k : F) * (-(N : F)) ^ (j.val-k) * z ^ k), sub_eq_add_neg, add_pow]
  have he : ∑ k ∈ range s, (j.val.choose k : F) * (-(N : F)) ^ (j.val-k) * z ^ k =
      ∑ k ∈ range (j.val+1), (j.val.choose k : F) * (-(N : F)) ^ (j.val-k) * z ^ k := by
    symm
    apply sum_subset (range_mono j.isLt)
    intro k _ hk
    have hl : j.val < k := by rw [mem_range] at hk; omega
    rw [Nat.choose_eq_zero_of_lt hl, Nat.cast_zero, zero_mul, zero_mul]
  rw [he]
  apply sum_congr rfl
  intro k _
  ring

/-- The Euler coordinate of one monomial. -/
theorem vector_monomial (t : Fin 2) (k : Fin s) (n : ℕ) (c : F) :
    orbitVector 2 s (-1) (C c * X ^ n) (t,k) =
      ((n : F) + 1) ^ k.val * selectResidue 2 t.val (-1) (C c * X ^ n) := by
  change selectResidue _ _ _ ((euler F ^ k.val) _) = _
  rw [C_mul', map_smul, euler_power, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [map_smul, smul_eq_mul]
  ring

/-- The translation exactly undoes multiplication by X^N. -/
theorem move_power (s N : ℕ) (P : F[X]) :
    move s N (orbitVector 2 s (-1) (X ^ N * P)) = orbitVector 2 s (-1) P := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [mul_add, map_add, map_add, hp, hq, map_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_add]
    funext ⟨t,j⟩
    rw [move_apply, vector_monomial]
    simp_rw [vector_monomial, ← mul_assoc]
    rw [← sum_mul, bin_sum, mul_left_comm, phase_select, Nat.cast_add,
      show (N : F) + n + 1 - N = n + (1 : F) by ring]

/-- Translation of an inverse class, expressed without adjoining a root. -/
theorem move_class [CharZero F] {P Q : F[X]} {N : ℕ}
    (he : circle F s ∣ X ^ N * Q - P) :
    orbitVector 2 s (-1) Q = move s N (orbitVector 2 s (-1) P) := by
  have hv := (orbit_vector_zero (by decide : 0 < 2) (neg_ne_zero.mpr one_ne_zero)
    s _).mpr he
  rw [map_sub, sub_eq_zero] at hv
  rw [← hv, move_power]

end OddZeta.V3.Quotient.Window

#lint+ docBlameThm
