module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingTails
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rational upper bounds for two reflected logarithm tails · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


open Filter
open scoped Topology

/-- A telescoping majorant for two tails. The last value can be kept
constant after a finite initial interval. -/
theorem residual_bound (r : ℝ) (hr : 0 ≤ r) (x : ℂ) (u v : ℕ → ℂ) (F : ℕ → ℝ)
    (hp : ∀ n, 0 ≤ F n)
    (h : ∀ n, ‖u (n + 1)‖ + ‖v n‖ ≤ r ^ n * ‖x‖ * (F n - r * F (n + 1))) (N : ℕ) :
    (∑ n ∈ range N, ‖u (n + 1)‖) + (∑ n ∈ range N, ‖v n‖) ≤ ‖x‖ * F 0 := by
  have ht (n : ℕ) : ‖u (n + 1)‖ + ‖v n‖ ≤
      r ^ n * ‖x‖ * F n - r ^ (n + 1) * ‖x‖ * F (n + 1) := by
    refine (h n).trans_eq ?_
    rw [pow_succ]
    ring
  rw [← sum_add_distrib]
  refine (sum_le_sum (fun n _ => ht n)).trans ?_
  rw [sum_range_sub' (fun n => r ^ n * ‖x‖ * F n), pow_zero, one_mul]
  exact sub_le_self _ (mul_nonneg (by positivity) (hp N))

/-- Incompatibility with a zero limit. No interchange of conditionally
convergent series is used. -/
theorem residual_impossible (r : ℝ) (hr : 0 ≤ r) (u v : ℕ → ℂ) (F : ℕ → ℝ)
    (hu : u 0 ≠ 0) (hp : ∀ n, 0 ≤ F n) (hf : F 0 < 1)
    (h : ∀ n, ‖u (n + 1)‖ + ‖v n‖ ≤ r ^ n * ‖u 0‖ * (F n - r * F (n + 1)))
    (hl : Tendsto (fun n : ℕ => (∑ k ∈ range n, u k) + (∑ k ∈ range n, v k))
      atTop (𝓝 0)) : False := by
  have ha : ‖(0 : ℂ) - u 0‖ ≤ ‖u 0‖ * F 0 := by
    apply le_of_tendsto (hl.sub_const (u 0)).norm
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [sum_range_succ' u, add_right_comm, add_sub_cancel_right]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sum_le _ _) (norm_sum_le _ _)).trans ?_)
    have hu' : (∑ k ∈ range m, ‖u (k + 1)‖) ≤
        ∑ k ∈ range (m + 1), ‖u (k + 1)‖ := by
      rw [sum_range_succ]
      exact le_add_of_nonneg_right (norm_nonneg _)
    exact (add_le_add_left hu' _).trans (residual_bound r hr (u 0) u v F hp h (m + 1))
  rw [zero_sub, norm_neg] at ha
  apply (not_lt_of_ge ha)
  simpa only [mul_one] using mul_lt_mul_of_pos_left hf (norm_pos_iff.mpr hu)

/-- Bound on the sum of one positive and one reflected term after dividing
out the leading norm and geometric factor. -/
def pairCost (B r s : ℝ) (n : ℕ) : ℝ :=
  r / (B * (n + 1) + 1) + s / (B * (n + 1) - 1)

/-- The pair bound decreases with the index. -/
theorem pairCost_anti {B r s : ℝ} (hB : 2 ≤ B) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Antitone (pairCost B r s) := by
  intro i j hij
  have hb : 0 < B := by linarith
  have hpos : 0 < B * (i + 1 : ℝ) - 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) i]
  unfold pairCost
  gcongr

/-- The six rational constants used for the initial costs and residual tail. -/
def six (a b c d e f : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

/-- Six rational inequalities control all indices by monotonicity. -/
theorem six_check {B r s a b c d e f : ℝ} (hB : 2 ≤ B) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hp : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ f)
    (h : pairCost B r s 0 ≤ a - r*b ∧ pairCost B r s 1 ≤ b - r*c ∧
      pairCost B r s 2 ≤ c - r*d ∧ pairCost B r s 3 ≤ d - r*e ∧
      pairCost B r s 4 ≤ e - r*f ∧ pairCost B r s 5 ≤ f - r*f) :
    (∀ n, 0 ≤ six a b c d e f n) ∧
    ∀ n, pairCost B r s n ≤ six a b c d e f n - r * six a b c d e f (n + 1) := by
  obtain ⟨ha, hb, hc, hd, he, hf⟩ := hp
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅⟩ := h
  constructor
  · rintro (_ | (_ | (_ | (_ | (_ | n)))))
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · exact he
    · exact hf
  · rintro (_ | (_ | (_ | (_ | (_ | n)))))
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact (pairCost_anti hB hr hs (by omega : 5 ≤ n + 5)).trans h₅


end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
