module

import Batteries.Tactic.Lint
public import OddZeta.PhaseScales
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseAccuracy · v0.3.1

The rational test and its margin at every sufficiently large order.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Filter Finset Real Asym Asym.Ray
open scoped Topology


/-- An order and delay retained by the rational phase computation. -/
def Pass (n e : ℕ) : Prop :=
  e ≤ E n ∧ ∃ m : ℤ, (signal (E n) e).passes n m

/-- The cleared square test is equivalent to the real inequality. -/
theorem pass_iff {n e : ℕ} {m : ℤ} (hn : 0 < n) :
    (signal (E n) e).passes n m ↔
      (n:ℝ)^4 * |(approx n e:ℝ) - m| ≤ √(n:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Real.le_sqrt (by positivity) (by positivity),mul_pow,sq_abs,← pow_mul]
  change (n:ℚ)^7 * (approx n e - m)^2 ≤ 1 ↔ _
  rw [show (n:ℝ)^(4*2) = (n:ℝ) * (n:ℝ)^7 by ring, mul_assoc]
  conv_rhs => rhs; rw [←mul_one (n:ℝ)]
  rw [mul_le_mul_iff_right₀ hp]
  norm_cast

/-- The computed approximation consumes at most half the margin. -/
theorem precision :
    ∀ᶠ n : ℕ in atTop, ∀ e, e ≤ E n →
      2 * ((n:ℝ)^4 * |actual n e - (approx n e:ℝ)|) ≤ √(n:ℝ) := by
  filter_upwards [eventually_gt_atTop (0:ℕ),
    dyadic ((approx_error 8).scale 2) (by norm_num : (0:ℝ) < 1/2)] with n hn he
  intro e h
  have ht := he e h
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),le_div_iff₀ (by positivity),
    ←Real.sqrt_eq_rpow] at ht
  rw [mul_comm ((n:ℝ)^4),←mul_assoc]
  exact ht

/-- Every retained row gives an integral ordinate at the required precision. -/
theorem pass_near :
    ∀ᶠ n : ℕ in atTop, ∀ e, Pass n e →
      ∃ m : ℤ, |actual n e - m| ≤ 2/(n:ℝ)^3 := by
  filter_upwards [eventually_ge_atTop (1:ℕ),precision] with n hn h
  intro e p
  obtain ⟨he,m,hm⟩ := p
  refine ⟨m,?_⟩
  have h₀ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hu : √(n:ℝ) ≤ (n:ℝ) := by
    nlinarith [Real.sq_sqrt hp.le]
  have ha := (pass_iff hn).mp hm
  have hb := h e he
  have hc := mul_le_mul_of_nonneg_left
    (abs_sub_le (actual n e) (approx n e:ℝ) (m:ℝ))
      (by positivity : (0:ℝ) ≤ (n:ℝ)^4)
  rw [mul_add] at hc
  apply (le_div_iff₀ (by positivity)).mpr
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith [Real.sqrt_nonneg (n:ℝ)]

/-- Any integral comparison within half the margin is retained. -/
theorem include_near :
    ∀ᶠ n : ℕ in atTop, ∀ e, e ≤ E n → ∀ m : ℤ,
      2 * ((n:ℝ)^4 * |actual n e - m|) ≤ 1 → Pass n e := by
  filter_upwards [eventually_ge_atTop (1:ℕ),precision] with n hn h
  intro e he m hm
  refine ⟨he,m,(pass_iff hn).mpr ?_⟩
  have h₀ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hu := Real.sqrt_le_sqrt h₀
  rw [Real.sqrt_one] at hu
  have hc := mul_le_mul_of_nonneg_left
    (abs_sub_le (approx n e:ℝ) (actual n e) (m:ℝ))
      (by positivity : (0:ℝ) ≤ (n:ℝ)^4)
  rw [mul_add,abs_sub_comm (approx n e:ℝ) (actual n e)] at hc
  linarith [h e he]

end OddZeta.Search.Phase
end

#lint+ docBlameThm
