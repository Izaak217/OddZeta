module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitivePositive
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounding the constant profile from the first even progression · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


open Filter
open scoped Topology

variable {E g : ℕ} {t z : ℂ} {p B r s Y K : ℝ} {C : ℕ → ℝ}

/-- If the leading residual coefficient is zero, the whole residual
partial sum is bounded by the same pair certificate as its tail. -/
theorem residual_norm (hB : 2 ≤ B) (hg : 0 < g) (he : B * g ≤ E)
    (hr : ‖t‖ ^ E ≤ r) (hs : ‖t‖ ^ (E - 2 * g) ≤ s)
    (w v : ℕ → ℂ) (hw : w g = 0) (hY : 0 ≤ Y)
    (hm : ∀ j, 0 < j → ‖w (E * j + g)‖ ≤ Y * C j)
    (hv : ∀ j, 0 < j → ‖v (E * j - g)‖ ≤ Y * C j)
    (h : Majorant B r s C K) (n : ℕ) (hn : 0 < n) :
    ‖(∑ k ∈ range n, term t w (E * k + g)) +
      ∑ k ∈ range n, term (star t) v (E * (k + 1) - g)‖ ≤ (‖t‖ ^ g / g * Y) * K := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [sum_range_succ' (fun k => term t w (E * k + g)), mul_zero, zero_add,
    show term t w g = 0 by rw [term,hw,mul_zero], add_zero]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sum_le _ _) (norm_sum_le _ _)).trans ?_)
  have hu : (∑ k ∈ range m, ‖term t w (E * (k + 1) + g)‖) ≤
      ∑ k ∈ range (m + 1), ‖term t w (E * (k + 1) + g)‖ := by
    rw [sum_range_succ]
    exact le_add_of_nonneg_right (norm_nonneg _)
  exact (add_le_add_left hu _).trans (tail_bound hB hg he hr hs w v hY hm hv h (m + 1))

/-- A common constant term in both arms is bounded using only the
alternating residual terms. Positivity of the step power is essential. -/
theorem constant_bound (hB : 2 ≤ B) (hg : 0 < g) (hge : g < E) (he : B * g ≤ E)
    (hr : ‖t‖ ^ E ≤ r) (hs : ‖t‖ ^ (E - 2 * g) ≤ s) (ht : t ^ E = (p : ℂ))
    (hp : 0 ≤ p) (ht' : t ≠ 0) (w v : ℕ → ℂ) (hw : w g = z) (hY : 0 ≤ Y)
    (hm : ∀ j, 0 < j → ‖w (E * j + g) - z‖ ≤ Y * C j)
    (hv : ∀ j, 0 < j → ‖v (E * j - g) - z‖ ≤ Y * C j)
    (h : Majorant B r s C K)
    (hl : Tendsto (fun n : ℕ => (∑ k ∈ range n, term t w (E * k + g)) +
      ∑ k ∈ range n, term (star t) v (E * (k + 1) - g)) atTop (𝓝 0)) :
    ‖z‖ ≤ Y * K := by
  let w' := fun k => w k - z
  let v' := fun k => v k - z
  have hz : w' g = 0 := sub_eq_zero.mpr hw
  let X := (‖t‖ ^ g / g * Y) * K
  have hu : ‖term t (fun _ => z) g‖ ≤ ‖(0 : ℂ)‖ + X := by
    apply ge_of_tendsto (hl.norm.add_const X)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have ha := constant_arms hg hge ht hp ht' z n hn
    have hb := residual_norm hB hg he hr hs w' v' hz hY hm hv h n hn
    let a := (∑ k ∈ range n, term t w (E * k + g)) +
      ∑ k ∈ range n, term (star t) v (E * (k + 1) - g)
    let b := (∑ k ∈ range n, term t w' (E * k + g)) +
      ∑ k ∈ range n, term (star t) v' (E * (k + 1) - g)
    have heq : (∑ k ∈ range n, term t (fun _ => z) (E * k + g)) +
        (∑ k ∈ range n, term (star t) (fun _ => z) (E * (k + 1) - g)) = a - b := by
      simp only [a, b, term, w', v', mul_sub, sum_sub_distrib]
      abel
    rw [heq] at ha
    exact ha.trans ((norm_sub_le a b).trans (add_le_add le_rfl hb))
  unfold X at hu
  rw [norm_zero, zero_add, norm_term, mul_assoc (_ / _)] at hu
  exact le_of_mul_le_mul_left hu (by positivity)

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
