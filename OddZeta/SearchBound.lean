module

import Batteries.Tactic.Lint
public import OddZeta.SearchClear
public import OddZeta.SearchLogBound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchBound · v0.3.1

Uniform absolute coefficient bounds on every legal step and relative kernel.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

open Kernel Kernel.Den PowerSeries

/-- The positive form of the quadratic multiplier gives the constant 13. -/
theorem cert_bound {m u w : ℚ} (hm : 0 ≤ m) (hu : 1 ≤ u) (hm' : m ≤ w) (hu' : u ≤ w) :
    |cert m u| ≤ 13*w^2 := by
  rw [cert_shifted]
  have hq := sub_nonneg.mpr hu
  have hr : u-1 ≤ w := by linarith only [hu']
  rw [abs_of_nonneg (by positivity)]
  have he := pow_le_pow_left₀ hq hr 2
  have hf := pow_le_pow_left₀ hm hm' 2
  have hg := mul_le_mul hm' hr hq (hm.trans hm')
  nlinarith only [he, hf, hg]

namespace Box

/-- Both low coefficients of each step multiplier are uniformly bounded. -/
theorem step_bound {b : Box} (hb : b.Valid) {j u : ℕ} {o : Bool} (h : b.Legal j u o) :
    |coeff 0 (step j u o)| ≤ (b.large:ℚ) ∧ |coeff 1 (step j u o)| ≤ (b.large:ℚ) := by
  let W : ℚ := ((b.hi+b.right:ℕ):ℚ)
  have hu : (1:ℚ) ≤ u := by exact_mod_cast (hb.2.2.1.trans_le h.1.2.2.1)
  have hv : (u:ℚ) ≤ W := by
    unfold W
    exact_mod_cast h.1.2.2.2.trans (Nat.le_add_left b.right b.hi)
  have hj : ((j+1:ℕ):ℚ) ≤ W := by
    have := hb.2.2.1.trans_le hb.2.2.2
    have := h.1.2.1
    unfold W
    exact_mod_cast (by omega : j+1 ≤ b.hi+b.right)
  have hW := hu.trans hv
  have hl : (b.large:ℚ) = 13*W^2 := by rw [large, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hl]
  cases o with
  | false =>
    rw [(linear_pair j u).1, (linear_pair j u).2, abs_of_nonneg (by positivity),
      abs_neg, abs_of_pos (by norm_num : (0:ℚ) < 2)]
    rw [Nat.cast_succ] at hj
    constructor <;> nlinarith only [hv, hj, hW]
  | true =>
    have hd : (1:ℚ) ≤ ((4*j+2:ℕ):ℚ) := by exact_mod_cast (by omega : 1 ≤ 4*j+2)
    rw [(quadratic_pair j u).1, (quadratic_pair j u).2, abs_div, abs_div,
      abs_of_pos (lt_of_lt_of_le zero_lt_one hd), abs_neg]
    constructor
    · exact (div_le_self (abs_nonneg _) hd).trans (cert_bound (by positivity) hu hj hv)
    · apply le_trans (div_le_self (abs_nonneg _) hd)
      have hm : 0 ≤ ((j+1:ℕ):ℚ) := by positivity
      rw [abs_of_nonneg (by linarith only [hu, hm] :
        0 ≤ 4*(u:ℚ)+6*((j+1:ℕ):ℚ)-4)]
      nlinarith only [hv, hj, hW]

/-- The first two Taylor coefficients of a relative kernel are bounded by
one and by four times the maximal path length. -/
theorem transition_bound {b : Box} (hb : b.Valid) {j u : ℕ} (h : b.Inside j u) :
    |coeff 0 (b.transition j u)| ≤ 1 ∧
      |coeff 1 (b.transition j u)| ≤ 4*(b.span:ℚ) := by
  rw [transition_one hb h, transition_zero hb h, abs_mul]
  exact ⟨ratio_le hb h, (mul_le_mul_of_nonneg_right (ratio_le hb h)
    (abs_nonneg _)).trans (by rw [one_mul]; exact log_bound hb h)⟩

/-- Common magnitude bound for either contribution on any legal step. -/
theorem piece_bound {b : Box} (hb : b.Valid) {j u : ℕ} {o : Bool}
    (h : b.Legal j u o) {k : ℕ} (hk : k ≤ 1) :
    |coeff k (b.piece j u o)| ≤ (b.large:ℚ) * (1+4*b.span) := by
  obtain ⟨h₀,h₁⟩ := transition_bound hb h.1
  obtain ⟨hs,ht⟩ := step_bound hb h
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · rw [piece, product_zero, abs_mul]
    refine (mul_le_mul h₀ hs (abs_nonneg _) zero_le_one).trans ?_
    rw [one_mul]
    exact le_mul_of_one_le_right (by positivity) (by simp)
  · rw [piece, product_one]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul h₁ hs (abs_nonneg _) (by positivity))
      (mul_le_mul h₀ ht (abs_nonneg _) zero_le_one)).trans_eq ?_
    ring

end Box

end OddZeta.Search

#lint+ docBlameThm
