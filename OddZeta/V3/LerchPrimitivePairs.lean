module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveTelescoping
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sharp logarithm tails from an integral power comparison · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


open Filter
open scoped Topology

variable {g e a d : ℕ} {B r s : ℝ} {t : ℂ}

/-- Convert a bound on the lead position into the reflected radial
estimate. Only integral powers are used, even for odd denominators. -/
theorem reflected (he : 0 < e) (hd : 0 < d) (hg : d * g ≤ a * e)
    (hr : ‖t‖ ^ e ≤ r) (hr' : r ≤ 1) (hs : 0 ≤ s) (hp : r ^ (d - 2 * a) ≤ s ^ d) :
    ‖t‖ ^ (e - 2 * g) ≤ s := by
  have hx : (d - 2 * a) * e ≤ (e - 2 * g) * d := by
    rw [Nat.sub_mul, Nat.sub_mul]
    apply tsub_le_tsub
    · exact le_of_eq (Nat.mul_comm _ _)
    · nlinarith
  have hr0 : 0 ≤ r := (pow_nonneg (norm_nonneg t) _).trans hr
  apply le_of_pow_le_pow_left₀ (Nat.mul_pos hd he).ne' hs
  calc
    _ = (‖t‖ ^ e) ^ ((e - 2 * g) * d) := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring
    _ ≤ r ^ ((e - 2 * g) * d) := by gcongr
    _ ≤ r ^ ((d - 2 * a) * e) := pow_le_pow_of_le_one hr0 hr' hx
    _ ≤ _ := by rw [pow_mul, pow_mul]; gcongr

/-- Exact denominator bounds on both arms of the logarithmic expansion. -/
theorem denominators (hB : 2 ≤ B) (hg : 0 < g) (he : B * g ≤ e) (n : ℕ) :
    (B * (n + 1 : ℝ) + 1) * g ≤ ((e * (n + 1) + g : ℕ) : ℝ) ∧
    (B * (n + 1 : ℝ) - 1) * g ≤ ((e * (n + 1) - g : ℕ) : ℝ) := by
  have h₀ : (0 : ℝ) < g := by exact_mod_cast hg
  have h₁ : g ≤ e := by exact_mod_cast (show (g : ℝ) ≤ e by nlinarith)
  have h₂ : g ≤ e * (n + 1) := h₁.trans (Nat.le_mul_of_pos_right e (Nat.succ_pos n))
  rw [Nat.cast_sub h₂]
  push_cast
  have h := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ n + 1)
  constructor <;> nlinarith

/-- The pair estimate uses the leading coefficient as the reference. -/
theorem pair_bound (hB : 2 ≤ B) (hg : 0 < g) (he : B * g ≤ e)
    (hr : ‖t‖ ^ e ≤ r) (hs : ‖t‖ ^ (e - 2 * g) ≤ s)
    (w v : ℕ → ℂ) (hm : ∀ k, ‖w k‖ ≤ ‖w g‖) (hv : ∀ k, ‖v k‖ ≤ ‖w g‖) (n : ℕ) :
    ‖term t w (e * (n + 1) + g)‖ + ‖term (star t) v (e * (n + 1) - g)‖ ≤
      r ^ n * ‖term t w g‖ * pairCost B r s n := by
  have h₀ : (0 : ℝ) < g := by exact_mod_cast hg
  have h₁ : 2 * g ≤ e := by exact_mod_cast (show (2 : ℝ) * g ≤ e by nlinarith)
  have h₂ : 0 < B * (n + 1 : ℝ) - 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h₃ : 0 < B * (n + 1 : ℝ) + 1 := by linarith
  have hr0 : 0 ≤ r := (pow_nonneg (norm_nonneg _) _).trans hr
  have hs0 : 0 ≤ s := (pow_nonneg (norm_nonneg _) _).trans hs
  have hp : ‖t‖ ^ (e * (n + 1) + g) ≤ r ^ n * r * ‖t‖ ^ g := by
    rw [pow_add, pow_mul, pow_succ]
    gcongr
  have hn : ‖t‖ ^ (e * (n + 1) - g) ≤ r ^ n * s * ‖t‖ ^ g := by
    rw [show e * (n + 1) - g = e * n + (e - 2 * g) + g by rw [Nat.mul_succ]; omega,
      pow_add, pow_add, pow_mul]
    gcongr
  obtain ⟨ha, hb⟩ := denominators hB hg he n
  rw [norm_term, norm_term, norm_term, norm_star]
  calc
    _ ≤ (r ^ n * r * ‖t‖ ^ g) / ((B * (n + 1 : ℝ) + 1) * g) * ‖w g‖ +
        (r ^ n * s * ‖t‖ ^ g) / ((B * (n + 1 : ℝ) - 1) * g) * ‖w g‖ := by
      gcongr <;> first | exact hm _ | exact hv _
    _ = _ := by unfold pairCost; field_simp

/-- A finite majorant rules out the zero-limit equation at a maximal
coefficient of the frequency array. -/
theorem sharp_contraction (hB : 2 ≤ B) (hg : 0 < g) (he : B * g ≤ e)
    (hr : ‖t‖ ^ e ≤ r) (hs : ‖t‖ ^ (e - 2 * g) ≤ s)
    (ht : t ≠ 0) (w v : ℕ → ℂ) (hw : w g ≠ 0)
    (hm : ∀ k, ‖w k‖ ≤ ‖w g‖) (hv : ∀ k, ‖v k‖ ≤ ‖w g‖)
    (F : ℕ → ℝ) (hp : ∀ n, 0 ≤ F n) (hf : F 0 < 1)
    (hF : ∀ n, pairCost B r s n ≤ F n - r * F (n + 1))
    (hl : Tendsto (fun n : ℕ => (∑ k ∈ range n, term t w (e * k + g)) +
      ∑ k ∈ range n, term (star t) v (e * (k + 1) - g)) atTop (𝓝 0)) : False := by
  have hr0 := (pow_nonneg (norm_nonneg t) e).trans hr
  refine residual_impossible r hr0 (fun k => term t w (e * k + g))
    (fun k => term (star t) v (e * (k + 1) - g)) F ?_ hp hf ?_ hl
  · rw [mul_zero, zero_add]
    exact mul_ne_zero (div_ne_zero (pow_ne_zero _ ht) (Nat.cast_ne_zero.mpr hg.ne')) hw
  · intro n
    rw [mul_zero, zero_add]
    exact (pair_bound hB hg he hr hs w v hm hv n).trans
      (mul_le_mul_of_nonneg_left (hF n) (by positivity))


end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
