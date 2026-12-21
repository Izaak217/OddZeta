module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingContraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two projected logarithmic tails at a maximal Fourier mode · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical


variable {A B : ℝ} {e g : ℕ} {t : ℂ}

/-- A term from the projected expansion of minus the logarithm. -/
def term (t : ℂ) (w : ℕ → ℂ) (n : ℕ) : ℂ := t ^ n / (n : ℂ) * w n

/-- Its norm has no remaining phase or conjugation. -/
theorem norm_term (t : ℂ) (w : ℕ → ℂ) (n : ℕ) :
    ‖term t w n‖ = ‖t‖ ^ n / n * ‖w n‖ := by
  rw [term, norm_mul, norm_div, norm_pow, Complex.norm_natCast]

/-- Every positive higher term has denominator at least e. -/
theorem positive_tail (hB : 2 ≤ B) (hg : 0 < g) (he : B * g ≤ e)
    (ht : ‖t‖ ^ e = A⁻¹) (w : ℕ → ℂ) (hm : ∀ k, ‖w k‖ ≤ ‖w g‖) (n : ℕ) :
    ‖term t w (e * (n + 1) + g)‖ ≤
      A⁻¹ ^ n * (‖term t w g‖ * (A⁻¹ / B)) := by
  have ha : 0 ≤ A⁻¹ := by rw [← ht]; exact pow_nonneg (norm_nonneg _) _
  have hb : 0 < B := by linarith
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hle : B * g ≤ ((e * (n + 1) + g : ℕ) : ℝ) := by
    refine he.trans ?_
    exact_mod_cast le_trans (Nat.le_mul_of_pos_right e (Nat.succ_pos n)) (Nat.le_add_right _ _)
  rw [norm_term, norm_term, pow_add, pow_mul, ht, pow_succ]
  calc
    _ ≤ (A⁻¹ ^ n * A⁻¹ * ‖t‖ ^ g) / (B * g) * ‖w g‖ := by gcongr; exact hm _
    _ = _ := by field_simp

/-- For the negative tail, e ≥ 2g gives e(n+1)-g ≥ en+g. This bound absorbs
the conjugate radial factor without introducing a fractional power. -/
theorem negative_tail (hB : 2 ≤ B) (hg : 0 < g) (he : B * g ≤ e)
    (ht : ‖t‖ ^ e = A⁻¹) (ht' : ‖t‖ ≤ 1) (w v : ℕ → ℂ)
    (hm : ∀ k, ‖v k‖ ≤ ‖w g‖) (n : ℕ) :
    ‖term (star t) v (e * (n + 1) - g)‖ ≤
      A⁻¹ ^ n * (‖term t w g‖ * (B - 1)⁻¹) := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have h2 : 2 * g ≤ e := by
    exact_mod_cast (mul_le_mul_of_nonneg_right hB hg'.le).trans he
  have hb : 0 < B - 1 := by linarith
  have hge : g ≤ e * (n + 1) := by rw [Nat.mul_succ]; omega
  have hle : (B - 1) * g ≤ ((e * (n + 1) - g : ℕ) : ℝ) := by
    rw [Nat.cast_sub hge, sub_mul, one_mul]
    refine sub_le_sub ?_ le_rfl
    exact he.trans (by exact_mod_cast Nat.le_mul_of_pos_right e (Nat.succ_pos n))
  have hp : ‖t‖ ^ (e * (n + 1) - g) ≤ ‖t‖ ^ (e * n + g) := by
    apply pow_le_pow_of_le_one (norm_nonneg _) ht'
    rw [Nat.mul_succ]
    omega
  rw [norm_term, norm_term, norm_star]
  calc
    _ ≤ ‖t‖ ^ (e * n + g) / ((B - 1) * g) * ‖w g‖ := by gcongr; exact hm _
    _ = _ := by rw [pow_add, pow_mul, ht]; field_simp

/-- Vanishing of the full projected logarithm is impossible when the selected
frequency is maximal. The same theorem handles independent positive and negative
Fourier profiles, so no unproved reality of the weights is required. -/
theorem projected_nonzero (hA : 1 < A) (hB : 2 ≤ B) (hR : tailRatio A B < 1)
    (hg : 0 < g) (he : B * g ≤ e) (ht : ‖t‖ ^ e = A⁻¹) (ht' : ‖t‖ ≤ 1)
    (ht0 : t ≠ 0) (w v : ℕ → ℂ) (hw : w g ≠ 0)
    (hm : ∀ k, ‖w k‖ ≤ ‖w g‖) (hv : ∀ k, ‖v k‖ ≤ ‖w g‖) :
    (∑' n : ℕ, term t w (e * n + g)) +
        (∑' n : ℕ, term (star t) v (e * (n + 1) - g)) ≠ 0 := by
  have hu := positive_tail hB hg he ht w hm
  have ha : 0 ≤ A⁻¹ := inv_nonneg.mpr (by linarith)
  have hs : Summable (fun n : ℕ => term t w (e * n + g)) :=
    (summable_nat_add_iff 1).mp
      (geometric_bound ha (inv_lt_one_of_one_lt₀ hA) _ hu).1
  rw [hs.tsum_eq_zero_add, Nat.mul_zero, Nat.zero_add]
  exact contraction_of_ratio hA hR _
    (mul_ne_zero (div_ne_zero (pow_ne_zero _ ht0) (Nat.cast_ne_zero.mpr hg.ne')) hw)
    _ _ hu (negative_tail hB hg he ht ht' w v hv)

end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
