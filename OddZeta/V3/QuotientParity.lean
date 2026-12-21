module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientTurn
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientParity · v3.0.0

Tailored sampling, Vandermonde step. The unknown noncritical data
occupy complementary parity classes. Evaluation at ±j gives s distinct
nodes for each parity polynomial, with zero added for the odd polynomial.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window

open Polynomial Finset

variable {F : Type*} [Field F]

variable {s h : ℕ} {v : Coord s → F}

/-- In a difference with fixed π all critical coordinates vanish.
The exponent i=s−1−k corresponds to weight i+1. -/
def Pure (v : Coord s → F) : Prop :=
  ∀ t : Fin 2, ∀ k : Fin s, (s - 1 - k.val) % 2 = t.val → v (t, k) = 0

/-- One of the two alternating blocks of the first-beta row. -/
def block (h : ℕ) (v : Coord s → F) (t : Fin 2) : F[X] :=
  ∑ k : Fin s, C (bin F h (s - 1) k.val * v (t,k)) * X ^ (s - 1 - k.val)

/-- Degree bound for each block. -/
theorem block_bound (h : ℕ) (v : Coord s → F) (t : Fin 2) :
    (block h v t).natDegree ≤ s - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro k _
  apply natDegree_mul_le.trans
  rw [natDegree_C, natDegree_X_pow, zero_add]
  exact Nat.sub_le _ _

/-- The coefficients in the block are exactly the independent coordinates
times their nonzero binomial multipliers. -/
theorem block_coeff (h : ℕ) (v : Coord s → F) (t : Fin 2) (k : Fin s) :
    (block h v t).coeff (s - 1 - k.val) = bin F h (s - 1) k.val * v (t,k) := by
  rw [block, finsetSum_coeff, sum_eq_single_of_mem k (mem_univ _)]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
  intro i _ hi
  rw [coeff_C_mul_X_pow, ite_eq_right (by
    intro he
    apply hi
    ext
    omega)]

/-- Reflection acts by a constant sign on a pure parity block. -/
theorem Pure.reflect (hv : Pure v) (h : ℕ) (t : Fin 2) (x : F) :
    (block h v t).eval (-x) = (-1 : F) ^ (1 - t.val) * (block h v t).eval x := by
  rw [block, eval_finsetSum, eval_finsetSum, mul_sum]
  apply sum_congr rfl
  intro k _
  by_cases hk : (s - 1 - k.val) % 2 = t.val
  · simp [hv t k hk]
  have he : s - 1 - k.val = 2 * ((s - 1 - k.val) / 2) + (1 - t.val) := by omega
  have hn : (-x) ^ (s - 1 - k.val) = (-1 : F) ^ (1 - t.val) * x ^ (s - 1 - k.val) := by
    rw [neg_pow, he, pow_add (-1 : F), pow_mul, neg_one_sq, one_pow, one_mul]
  rw [eval_mul, eval_C, eval_pow, eval_X, eval_mul, eval_C, eval_pow, eval_X, hn,
    mul_left_comm]

/-- The polynomial for residue zero is odd and vanishes at zero. -/
theorem Pure.zero (hv : Pure v) (h : ℕ) : (block h v 0).eval 0 = 0 := by
  rw [block, eval_finsetSum]
  apply sum_eq_zero
  intro k _
  rw [eval_mul, eval_C, eval_pow, eval_X]
  by_cases hk : s - 1 - k.val = 0
  · rw [hv 0 k (by omega), mul_zero, zero_mul]
  rw [zero_pow hk, mul_zero]

/-- Each positive observation gives the corresponding parity polynomial. -/
theorem block_eval (h j : ℕ) (v : Coord s → F) (t : Fin 2) :
    (block h v t).eval (j : F) =
      ∑ k : Fin s, bin F (j*h) (s - 1) k.val * v (t,k) := by
  rw [block, eval_finsetSum]
  apply sum_congr rfl
  intro k _
  rw [eval_mul, eval_C, eval_pow, eval_X, bin, bin, Nat.cast_mul,
    show -((j : F) * h) = (- (h : F)) * j by ring, mul_pow]
  ring

/-- The two sets of integer interpolation nodes. -/
def spot (t : Fin 2) (i : Fin s) : ℤ :=
  2 * (i.val : ℤ) + t.val - 2 * ((s / 2 : ℕ) : ℤ)

/-- The signed interpolation nodes within each block are distinct. -/
theorem spot_injective [CharZero F] (t : Fin 2) :
    Function.Injective (fun i : Fin s => (spot t i : F)) := by
  intro i j he
  change (spot t i : F) = (spot t j : F) at he
  have hs : spot t i = spot t j := by exact_mod_cast he
  unfold spot at hs
  ext
  omega

/-- The positive samples and parity determine both polynomials. -/
theorem Pure.block_zero [CharZero F] (hv : Pure v) (hs : 0 < s) (h : ℕ)
    (he : ∀ j : ℕ, 0 < j → j ≤ s → ∀ t : Fin 2, j % 2 = t.val →
      (block h v t).eval (j : F) = 0) (t : Fin 2) : block h v t = 0 := by
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (spot_injective t)
  · intro i
    let z := spot t i
    have hz : z = 2 * (i.val : ℤ) + t.val - 2 * ((s / 2 : ℕ) : ℤ) := rfl
    change (block h v t).eval (z : F) = 0
    rcases lt_trichotomy z 0 with hn|hn|hn
    · have hneg : z = -(((-z).toNat : ℕ) : ℤ) := by omega
      rw [hneg, Int.cast_neg, Int.cast_natCast, hv.reflect,
        he _ (by omega) (by omega) t (by omega), mul_zero]
    · have ht : t = 0 := by ext; omega
      rw [hn, Int.cast_zero, ht, hv.zero]
    · rw [show z = (z.toNat : ℤ) by omega, Int.cast_natCast]
      exact he _ (by omega) (by omega) t (by omega)
  rw [Fintype.card_fin]
  exact (block_bound _ _ _).trans_lt (by omega)

/-- The first sign in the translated row never vanishes. -/
theorem phase_ne (F : Type*) [Field F] (N : ℕ) : phase F N 0 ≠ 0 := by
  simp [phase]

/-- The translated first-beta observations, at 1 through s, detect every
pure noncritical direction. -/
theorem Pure.detect [CharZero F] (hv : Pure v) (hs : 0 < s) (hh : Odd h)
    (he : ∀ j : ℕ, 0 < j → j ≤ s →
      move s (j*h) v (0, ⟨s - 1, by omega⟩) = 0) : v = 0 := by
  have hb : ∀ t, block h v t = 0 := by
    apply hv.block_zero hs
    intro j hj hjs t ht
    have he' := he j hj hjs
    have hmod : (j*h) % 2 = j % 2 := by
      obtain ⟨l, hl⟩ := hh
      rw [Nat.mul_mod, show h % 2 = 1 by omega, mul_one, Nat.mod_mod]
    have hturn : turn (j*h) 0 = t := by
      unfold turn
      rw [hmod]
      split <;> ext <;> omega
    rw [move_apply, hturn] at he'
    rw [block_eval]
    exact (mul_eq_zero.mp he').resolve_left (phase_ne _ _)
  funext ⟨t, k⟩
  have hz := block_coeff h v t k
  rw [hb, coeff_zero, eq_comm] at hz
  have hn : h ≠ 0 := by obtain ⟨l, hl⟩ := hh; omega
  have hb' : bin F h (s-1) k.val ≠ 0 := mul_ne_zero
    (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : k.val ≤ s-1)).ne')
    (pow_ne_zero _ (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn)))
  exact (mul_eq_zero.mp hz).resolve_left hb'

end OddZeta.V3.Quotient.Window

#lint+ docBlameThm
