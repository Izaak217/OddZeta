module

import Batteries.Tactic.Lint
public import OddZeta.SearchData
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchEval · v0.3.1

Executable rational evaluation by cached Taylor coefficients. The rational state uses no chosen partial-fraction coefficients.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

open Kernel PowerSeries

/-- The normalized kernel at a corner or an intermediate lattice point. -/
noncomputable def kernel (n u : ℕ) : ℚ⟦X⟧ := C (Z n)⁻¹ * F n u

/-- Taylor coefficients of the fourth power of a reciprocal pole. -/
def poleValue (u k : ℕ) : ℚ := ((3+k).choose 3:ℚ) / (u:ℚ)^(4+k)

/-- The order ratio, apart from the fourth power of the reciprocal pole. -/
def ratio (j : ℕ) : ℚ := -((j+1:ℕ):ℚ)^5 / ((4*j+2:ℕ):ℚ)

/-- Order recurrence for the normalized Taylor series. -/
theorem kernel_succ (j u : ℕ) : kernel (j+1) u =
    C (ratio j) * (pole (u+(j+1))^4 * kernel j u) := by
  have hz := Z_rec j
  rw [show 4*((j+1:ℕ):ℚ)-2 = ((4*j+2:ℕ):ℚ) by push_cast; ring] at hz
  have he : (Z (j+1))⁻¹ * ((j+1:ℕ):ℚ)^4 = ratio j * (Z j)⁻¹ := by
    have hj := Z_ne j
    have hj' := Z_ne (j+1)
    rw [ratio]
    field_simp
    linear_combination hz
  rw [kernel, kernel, F_succ, ← map_natCast (C (R := ℚ)) (j+1), ← map_pow,
    ← mul_assoc (C (Z (j+1))⁻¹), ← mul_assoc _ _ (pole (u+(j+1))^4),
    ← map_mul, he, map_mul]
  ring

/-- The quadratic multiplier in ordinary order steps. -/
noncomputable def quadratic (j u : ℕ) : ℚ⟦X⟧ :=
  cert ((j+1:ℕ):ℚ⟦X⟧) (D u)

/-- The three nonzero coefficients of the quadratic multiplier. -/
theorem quadratic_eq (j u : ℕ) : quadratic j u =
    C (cert ((j+1:ℕ):ℚ) (u:ℚ)) -
    C (4*(u:ℚ)+6*((j+1:ℕ):ℚ)-4) * X + C 2 * X^2 := by
  simp only [quadratic, cert, D, map_mul, map_add, map_sub, map_ofNat, map_natCast, map_pow]
  ring

/-- Normalized order step as a coefficient identity for all degrees. -/
theorem order_step (k j u : ℕ) : scale k * ((4*j+2:ℕ):ℚ) *
    (R k u (j+1)-R k u j) = coeff k (quadratic j u * kernel j u) := by
  rw [kernel, mul_left_comm, coeff_C_mul, quadratic, ← SingleRow.order_identity]
  have hz := Z_ne j
  field_simp

/-- Order step for a normalized coefficient vector truncated after k. -/
def advance (j u : ℕ) (f : ℕ → ℚ) (k : ℕ) : ℚ :=
  ratio j * ∑ i ∈ range (k+1), poleValue (u+(j+1)) i * f (k-i)

/-- The current vector only needs coefficients up to the requested degree. -/
theorem advance_spec {f : ℕ → ℚ} {j u k : ℕ}
    (hf : ∀ i ≤ k, f i = coeff i (kernel j u)) :
    advance j u f k = coeff k (kernel (j+1) u) := by
  rw [advance, kernel_succ, coeff_C_mul, coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i l => coeff i (pole (u+(j+1))^4) * coeff l (kernel j u))]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [hf _ (Nat.sub_le _ _), show 4 = 3+1 by rfl, pole_pow]
  rfl

/-- Shift the coefficient sequence by multiplication by X. -/
def delay (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | k+1 => f k

/-- A shift of the stored coefficients realizes multiplication by X. -/
theorem delay_spec {f : ℕ → ℚ} {P : ℚ⟦X⟧} {k : ℕ}
    (hf : ∀ i ≤ k, f i = coeff i P) : delay f k = coeff k (X*P) := by
  cases k with
  | zero => rw [delay, coeff_zero_X_mul]
  | succ k => rw [delay, coeff_succ_X_mul, hf _ (by omega)]

/-- Contribution of an order step to the numerator before division by the scale. -/
def stepValue (j u k : ℕ) (f : ℕ → ℚ) : ℚ :=
  cert ((j+1:ℕ):ℚ) (u:ℚ) * f k - (4*(u:ℚ)+6*((j+1:ℕ):ℚ)-4) * delay f k +
    2 * delay (delay f) k

/-- The quadratic increment uses only the last three available coefficients. -/
theorem stepValue_spec {f : ℕ → ℚ} {j u k : ℕ}
    (hf : ∀ i ≤ k, f i = coeff i (kernel j u)) :
    stepValue j u k f = scale k * ((4*j+2:ℕ):ℚ) * (R k u (j+1)-R k u j) := by
  have hd : ∀ i ≤ k, delay f i = coeff i (X * kernel j u) :=
    fun _ hi => delay_spec (fun i h => hf i (h.trans hi))
  rw [order_step, quadratic_eq, add_mul, sub_mul, mul_assoc (C (2:ℚ)),
    mul_assoc (C (4*(u:ℚ)+6*((j+1:ℕ):ℚ)-4)), map_add, map_sub, coeff_C_mul,
    coeff_C_mul, coeff_C_mul, sq, mul_assoc X, stepValue, hf _ le_rfl, hd _ le_rfl, delay_spec hd]

/-- Store all requested coefficients once per step, including coefficient zero. -/
@[macro_inline] def cache (k : ℕ) (f : ℕ → ℚ) : ℕ → ℚ :=
  let a := Array.ofFn (fun i : Fin (k+1) => f i)
  fun i => (a[i]?).getD 0

/-- A read inside the stored range is exact. -/
theorem cache_eq {i k : ℕ} (hi : i ≤ k) (f : ℕ → ℚ) : cache k f i = f i := by
  simp [cache, Array.getElem?_ofFn, hi]

/-- Simultaneous evaluation of the normalized kernel and one rational row. -/
def state (k u : ℕ) : ℕ → (ℕ → ℚ) × ℚ
  | 0 => (cache k (fun i => 2 * poleValue u i), Kernel.H (k+3) (u-1))
  | j+1 =>
    let s := state k u j
    (cache k (advance j u s.1),
      s.2 + stepValue j u k s.1 / (scale k * ((4*j+2:ℕ):ℚ)))

/-- Both components of the rational computation agree with the formal series. -/
theorem state_spec (k u n : ℕ) :
    (∀ i ≤ k, (state k u n).1 i = coeff i (kernel n u)) ∧
      (state k u n).2 = R k u n := by
  induction n with
  | zero =>
    constructor
    · intro i hi
      change cache k (fun l => 2*poleValue u l) i = _
      rw [cache_eq hi, kernel, coeff_C_mul, F_zero, show 4 = 3+1 by rfl, pole_pow]
      norm_num [Z, poleValue]
    · simp [state, R, edge, correction]
  | succ j ih =>
    constructor
    · intro i hi
      change cache k (advance j u (state k u j).1) i = _
      rw [cache_eq hi]
      exact advance_spec (fun l hl => ih.1 l (hl.trans hi))
    · change (state k u j).2 + stepValue j u k (state k u j).1 / _ = _
      rw [ih.2, stepValue_spec ih.1, mul_div_cancel_left₀ _ (mul_ne_zero
        (scale_pos k).ne' (by positivity))]
      ring

/-- Computable rational approximation in the order of arguments used by Appendix A. -/
def row (k n N : ℕ) : ℚ := (state k N n).2

/-- The order recursion computes the original rational value exactly. -/
theorem row_eq (k n N : ℕ) : row k n N = R k N n := (state_spec k N n).2

end OddZeta.Search

#lint+ docBlameThm
