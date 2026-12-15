module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowSeedMass
/-! # OddZeta.SingleRowSmaller · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den PowerSeries

/-- The cubic binomial in the fourfold pole. -/
theorem choose_three (k : ℕ) : ((3+k).choose 3:ℚ) =
    ((k:ℚ)+3)*((k:ℚ)+2)*((k:ℚ)+1)/6 := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.add_one_mul_choose_eq (2+k) 2)
  rw [show 2+k+1=3+k by omega,Nat.cast_mul,Nat.cast_mul,Nat.cast_choose_two] at h
  push_cast at h
  linarith

/-- Bounding the tail factor by the identity leaves two explicit simple
coefficient calculations, valid at every order. -/
theorem pole_estimate (k : ℕ) {n u : ℕ} (hu : 0 < u) (hn : n ≤ u) :
    term k n u ≤ ((k:ℚ)+9)/(12*(u:ℚ)^(3+k)) := by
  have h2 := tail_dominated 2 n hu k
  have h3 := tail_dominated 3 n hu k
  rw [term, G_positive_form n hu, add_mul, mul_assoc, mul_assoc, map_add,
    coeff_natCast_mul, show (2 : ℚ⟦X⟧) = C (2 : ℚ) from (map_ofNat _ _).symm,
    coeff_C_mul]
  apply le_trans (div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left h2 (by norm_num))
    (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))) (scale_pos k).le)
  have hle : (n:ℚ) ≤ u := Nat.cast_le.mpr hn
  refine (div_le_div_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hle (pole_pow_pos hu 3 k).le)) (scale_pos k).le).trans_eq ?_
  rw [pole_pow,pole_pow,choose_three,Nat.cast_choose_two,scale,
    show 3+1+k=3+k+1 by omega,pow_succ]
  push_cast
  field_simp
  ring

/-- At a start at least two the order factor is absorbed by the powers
of the starting index. -/
theorem order_factor {u : ℕ} (hu : 2 ≤ u) {k : ℕ} (hk : 0 < k) :
    (k:ℚ)+9 ≤ 5*(u:ℚ)^k := by
  have hu' : (2:ℚ) ≤ u := by exact_mod_cast hu
  induction k, hk using Nat.le_induction with
  | base => norm_num; linarith
  | succ k _ ih =>
    have h := mul_le_mul_of_nonneg_left hu' (show 0 ≤ 5*(u:ℚ)^k by positivity)
    rw [Nat.cast_add,Nat.cast_one,pow_succ]
    linarith [Nat.cast_nonneg (α:=ℚ) k]

/-- A telescoping majorant for each summand in every positive order. -/
theorem summand_estimate {k n u : ℕ} (hk : 0 < k) (hu : 2 ≤ u) (hn : n ≤ u) (j : ℕ) :
    term k n (u+j) ≤ 5/12 * (1/((j:ℚ)+1) - 1/((j:ℚ)+2)) := by
  have hx : 0 < u+j := by omega
  have hy : (j:ℚ)+2 ≤ ((u+j:ℕ):ℚ) := by exact_mod_cast (show j+2 ≤ u+j by omega)
  refine (pole_estimate k hx (by omega)).trans ?_
  refine (div_le_div_of_nonneg_right (order_factor (by omega : 2 ≤ u+j) hk)
    (by positivity)).trans ?_
  have ht : ((j:ℚ)+1)*((j:ℚ)+2) ≤ ((u+j:ℕ):ℚ)^3 := by
    refine (mul_le_mul (by linarith : (j:ℚ)+1 ≤ ((u+j:ℕ):ℚ)) hy (by positivity)
      (by positivity)).trans ?_
    rw [← sq]
    exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℚ) j]) (by decide)
  rw [pow_add]
  field_simp
  linarith

/-- Every shorter row needed in the no-carry descent has uniformly
small error. This includes the zeroth order-index m=0. -/
theorem smaller_error {k n u : ℕ} (hk : 0 < k) (hu : 2 ≤ u) (hn : n ≤ u) :
    J k u n ≤ 5/12 := by
  have hu' : 0 < u := by omega
  rw [rectangle k n hu']
  apply le_of_tendsto' (J_hasSum k n hu').tendsto_sum_nat
  intro N
  let f := fun i : ℕ => 1/((i:ℝ)+1)
  calc
    _ ≤ ∑ j ∈ range N, 5/12 * (f j - f (j+1)) := by
      refine sum_le_sum fun j _ => ?_
      have h := Rat.cast_le (K:=ℝ) |>.mpr (summand_estimate hk hu hn j)
      unfold f
      push_cast at h ⊢
      rwa [add_assoc,one_add_one_eq_two]
    _ ≤ 5/12 := by
      rw [← mul_sum,sum_range_sub']
      unfold f
      norm_num
      have : 0 ≤ 1 / ((N:ℝ)+1) := by positivity
      linarith

/-- The first positive term alone gives the uniform lower bound one. -/
theorem zeta_one (k : ℕ) : 1 ≤ zetaReal (k+3) := by
  have h := (zetaReal_summable (show 1 < k+3 by omega)).sum_le_tsum
    (s:={0}) (by intros; positivity)
  simpa [zetaReal] using h

/-- Uniform positivity and an upper bound for every smaller row used by
the general descent. No parity or zero-index case is required. -/
theorem smaller_bounds {k n u : ℕ} (hk : 0 < k) (hu : 2 ≤ u) (hn : n ≤ u) :
    0 < R k u n ∧ (R k u n:ℝ) ≤ zetaReal (k+3)+1 := by
  have ht := smaller_error hk hu hn
  have hj := J_pos k n (by omega : 0 < u)
  have he := rectangle k n (by omega : 0 < u)
  have hz : (1:ℝ)/2 ≤ |(Z n:ℝ)| := by
    have hc : (1:ℝ) ≤ n.centralBinom := by exact_mod_cast Nat.centralBinom_pos n
    rw [Z]
    push_cast
    rw [abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg
      (Nat.cast_nonneg _),abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have hb := mul_le_mul_of_nonneg_right hz (abs_nonneg (zetaReal (k+3) - (R k u n:ℝ)))
  rw [← abs_mul,← he,abs_of_pos hj] at hb
  constructor
  · have hh : 0 < (R k u n:ℝ) := by
      linarith [zeta_one k,le_abs_self (zetaReal (k+3) - (R k u n:ℝ))]
    exact_mod_cast hh
  linarith [neg_le_abs (zetaReal (k+3) - (R k u n:ℝ))]

end OddZeta.SingleRow

#lint+ docBlameThm

