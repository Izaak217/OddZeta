module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two-sided logarithmic estimates with nonconstant coefficient bounds · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


open Filter
open scoped Topology

variable {g e : ℕ} {B r s Y : ℝ} {t : ℂ}

/-- Each term pair can be bounded using only the two coefficients that
actually occur. This retains restrictions by residue class in the tail. -/
theorem pair_local (hB : 2 ≤ B) (hg : 0 < g) (he : B * g ≤ e)
    (hr : ‖t‖ ^ e ≤ r) (hs : ‖t‖ ^ (e - 2 * g) ≤ s)
    (w v : ℕ → ℂ) (n : ℕ) {A : ℝ} (hm : ‖w (e * (n + 1) + g)‖ ≤ A)
    (hv : ‖v (e * (n + 1) - g)‖ ≤ A) :
    ‖term t w (e * (n + 1) + g)‖ + ‖term (star t) v (e * (n + 1) - g)‖ ≤
      r ^ n * (‖t‖ ^ g / g * A) * pairCost B r s n := by
  have hA := (norm_nonneg _).trans hm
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
  rw [norm_term, norm_term, norm_star]
  calc
    _ ≤ (r ^ n * r * ‖t‖ ^ g) / ((B * (n + 1 : ℝ) + 1) * g) * A +
        (r ^ n * s * ‖t‖ ^ g) / ((B * (n + 1 : ℝ) - 1) * g) * A := by
      gcongr
    _ = _ := by unfold pairCost; field_simp

/-- The initial majorant can be any nonnegative real number. -/
theorem weighted_sum (r : ℝ) (hr : 0 ≤ r) (x : ℝ) (hx : 0 ≤ x) (u v : ℕ → ℂ) (F : ℕ → ℝ)
    (hp : ∀ n, 0 ≤ F n)
    (h : ∀ n, ‖u (n + 1)‖ + ‖v n‖ ≤ r ^ n * x * (F n - r * F (n + 1))) (N : ℕ) :
    (∑ n ∈ range N, ‖u (n + 1)‖) + (∑ n ∈ range N, ‖v n‖) ≤ x * F 0 := by
  have ht (n : ℕ) : ‖u (n + 1)‖ + ‖v n‖ ≤
      r ^ n * x * F n - r ^ (n + 1) * x * F (n + 1) := by
    refine (h n).trans_eq ?_
    rw [pow_succ]
    ring
  rw [← sum_add_distrib]
  refine (sum_le_sum (fun n _ => ht n)).trans ?_
  rw [sum_range_sub' (fun n => r ^ n * x * F n), pow_zero, one_mul]
  exact sub_le_self _ (mul_nonneg (mul_nonneg (pow_nonneg hr _) hx) (hp N))

/-- A finite arithmetic cost certificate, allowing the pairwise coefficient
bounds to vary with the position in the progression. -/
def Majorant (B r s : ℝ) (C : ℕ → ℝ) (K : ℝ) : Prop :=
  ∃ F : ℕ → ℝ, F 0 = K ∧ (∀ n, 0 ≤ F n) ∧
    ∀ n, C (n + 1) * pairCost B r s n ≤ F n - r * F (n + 1)

/-- The geometric cost bound applies to every partial sum. -/
theorem tail_bound {C : ℕ → ℝ} {K : ℝ} (hB : 2 ≤ B) (hg : 0 < g) (he : B * g ≤ e)
    (hr : ‖t‖ ^ e ≤ r) (hs : ‖t‖ ^ (e - 2 * g) ≤ s)
    (w v : ℕ → ℂ) (hY : 0 ≤ Y)
    (hm : ∀ j, 0 < j → ‖w (e * j + g)‖ ≤ Y * C j)
    (hv : ∀ j, 0 < j → ‖v (e * j - g)‖ ≤ Y * C j)
    (h : Majorant B r s C K) (N : ℕ) :
    (∑ k ∈ range N, ‖term t w (e * (k + 1) + g)‖) +
    (∑ k ∈ range N, ‖term (star t) v (e * (k + 1) - g)‖) ≤
      (‖t‖ ^ g / g * Y) * K := by
  obtain ⟨F,rfl,hp,hF⟩ := h
  apply weighted_sum r ((pow_nonneg (norm_nonneg t) e).trans hr) _ (by positivity)
    (fun k => term t w (e * k + g)) (fun k => term (star t) v (e * (k + 1) - g)) F hp _ N
  intro n
  have hr0 := (pow_nonneg (norm_nonneg t) e).trans hr
  refine (pair_local hB hg he hr hs w v n (hm _ (Nat.succ_pos n)) (hv _ (Nat.succ_pos n))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hF n)
    (by positivity : 0 ≤ r ^ n * (‖t‖ ^ g / g * Y)))
  exact le_of_eq (by ring)

/-- At a solution of the two logarithm equations one can bound the
leading coefficient directly in terms of any majorant. -/
theorem lead_bound {C : ℕ → ℝ} {K : ℝ} (hB : 2 ≤ B) (hg : 0 < g) (he : B * g ≤ e)
    (hr : ‖t‖ ^ e ≤ r) (hs : ‖t‖ ^ (e - 2 * g) ≤ s) (ht : t ≠ 0)
    (w v : ℕ → ℂ) (hY : 0 ≤ Y)
    (hm : ∀ j, 0 < j → ‖w (e * j + g)‖ ≤ Y * C j)
    (hv : ∀ j, 0 < j → ‖v (e * j - g)‖ ≤ Y * C j)
    (h : Majorant B r s C K)
    (hl : Tendsto (fun n : ℕ => (∑ k ∈ range n, term t w (e * k + g)) +
      ∑ k ∈ range n, term (star t) v (e * (k + 1) - g)) atTop (𝓝 0)) :
    ‖w g‖ ≤ Y * K := by
  let u := fun k => term t w (e * k + g)
  let z := fun k => term (star t) v (e * (k + 1) - g)
  have ha : ‖0 - u 0‖ ≤ (‖t‖ ^ g / g * Y) * K := by
    apply le_of_tendsto (hl.sub_const (u 0)).norm
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    change ‖((∑ k ∈ range (m + 1), u k) + ∑ k ∈ range (m + 1), z k) - u 0‖ ≤ _
    rw [sum_range_succ' u, add_right_comm, add_sub_cancel_right]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sum_le _ _) (norm_sum_le _ _)).trans ?_)
    have hu : (∑ k ∈ range m, ‖u (k + 1)‖) ≤ ∑ k ∈ range (m + 1), ‖u (k + 1)‖ := by
      rw [sum_range_succ]
      exact le_add_of_nonneg_right (norm_nonneg _)
    exact (add_le_add_left hu _).trans (tail_bound hB hg he hr hs w v hY hm hv h (m + 1))
  unfold u at ha
  rw [zero_sub, norm_neg, mul_zero, zero_add, norm_term, mul_assoc (_ / _)] at ha
  exact le_of_mul_le_mul_left ha (by positivity)

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
