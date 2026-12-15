module

import Batteries.Tactic.Lint
public import OddZeta.RaysTaylor
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysAverage · v0.3.1

A simultaneous averaged error estimate for every integral delay.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Ray

open Filter Finset Curve Topology


open Kernel Set Real MeasureTheory

variable {A : ℕ} {f : ℕ → ℝ → ℝ} {w : ℕ → ℝ → ℝ}

namespace Regular

/-- Control the large arguments of the whole Taylor remainder. -/
theorem far_bound (H : Regular A f) (d : ℕ) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (e : ℕ) (t : ℝ), 0 < t →
      |f e t - approximation A f e d t| ≤ C*(1+(e:ℝ))^(d+2)*(max 1 |t-point A|)^m := by
  obtain ⟨m,B,hB,hg⟩ := H.globalBound
  obtain ⟨C,hC,hc⟩ := H.poly_bound d
  refine ⟨m+d,B+C,add_nonneg hB hC,fun e t ht => ?_⟩
  rw [add_mul,add_mul]
  apply (abs_sub _ _).trans
  apply add_le_add ((hg e t ht).trans ?_) ((hc e t).trans ?_)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left
      (le_self_pow₀ (by simp) (by omega)) hB)
      (pow_le_pow_right₀ (le_max_left _ _) (by omega)) (by positivity) (by positivity)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by simp) (by omega)) hC)
      (pow_le_pow_right₀ (le_max_left _ _) (by omega)) (by positivity) (by positivity)

/-- The local bound of even order extends globally with one extra even moment. -/
theorem global_remainder (H : Regular A f) (d : ℕ) :
    ∃ (m : ℕ) (C : ℝ), d+1 ≤ m ∧ 0 ≤ C ∧ ∀ (e : ℕ) (t : ℝ), 0 < t →
      |f e t - approximation A f e (2*d+1) t| ≤ C*(1+(e:ℝ))^(2*d+3)*
        ((t-point A)^(2*(d+1))+(t-point A)^(2*m)) := by
  obtain ⟨k,B,hB,hg⟩ := H.far_bound (2*d+1)
  obtain ⟨L,hL,he⟩ := H.local_remainder (2*d+1)
  let δ := point A/2
  have hδ : 0 < δ := half_pos (point_pos H.pos)
  let C := L+B+B/δ^(2*(d+1))
  have h0 : 0 ≤ B/δ^(2*(d+1)) := by positivity
  have h1 : L ≤ C := by unfold C; linarith
  have h2 : B ≤ C := by unfold C; linarith
  have h3 : B/δ^(2*(d+1)) ≤ C := by unfold C; linarith
  have hc := hB.trans h2
  refine ⟨d+1+k,C,by omega,hc,fun e t ht => ?_⟩
  rw [← (even_two_mul (d+1)).pow_abs, ← (even_two_mul (d+1+k)).pow_abs]
  by_cases h : |t-point A| ≤ δ
  · apply (he e t h).trans
    rw [show 2*d+1+1 = 2*(d+1) by omega]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity))
      (le_add_of_nonneg_right (by positivity)) (by positivity) (by positivity)
  apply (hg e t ht).trans
  rcases le_total |t-point A| 1 with h' | h'
  · rw [max_eq_left h', one_pow, mul_one,mul_right_comm C]
    have hm : B ≤ C * δ^(2*(d+1)) := (div_le_iff₀ (by positivity)).mp h3
    exact mul_le_mul_of_nonneg_right (hm.trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ hδ.le (le_of_not_ge h) _).trans
        (le_add_of_nonneg_right (by positivity))) hc)) (by positivity)
  · rw [max_eq_right h']
    exact mul_le_mul (mul_le_mul_of_nonneg_right h2 (by positivity))
      ((pow_le_pow_right₀ h' (by omega : k ≤ 2*(d+1+k))).trans
        (le_add_of_nonneg_left (by positivity))) (by positivity) (by positivity)

end Regular

namespace Law

/-- Integrability of each Taylor polynomial under the normalized law. -/
theorem approximation_integrable (M : Law A w) (f : ℕ → ℝ → ℝ) (e d : ℕ)
    {n : ℕ} (hn : 0 < n) :
    IntegrableOn (fun t => w n t * approximation A f e d t) (Set.Ioi 0) := by
  simp only [approximation, mul_sum, mul_left_comm (w n _) (coefficient A f e _)]
  exact integrable_finsetSum _ fun i _ => Integrable.const_mul (M.integrable n hn i) _

/-- The average of each Taylor polynomial is a finite combination of moments. -/
theorem approximation_expect (M : Law A w) (f : ℕ → ℝ → ℝ) (e d : ℕ)
    {n : ℕ} (hn : 0 < n) :
    expect w n (approximation A f e d) = ∑ i ∈ range (d+1),
      coefficient A f e i * centered A w n i := by
  simp only [expect, approximation, mul_sum, mul_left_comm (w n _) (coefficient A f e _)]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro i _
    rw [integral_const_mul, centered, expect]
  · intro i _
    exact Integrable.const_mul (M.integrable n hn i) _

/-- Before exponential rescaling, every delay has this same Taylor bound.
The majorant sequence is independent of the delay. -/
theorem averaged (M : Law A w) (H : Regular A f) (d : ℕ) :
    ∃ T : ℕ → ℝ, Err (d+1) T ∧ ∀ n : ℕ, 0 < n → ∀ e : ℕ,
      |expect w n (f e) - ∑ i ∈ range (2*d+2),
        coefficient A f e i * centered A w n i| ≤ (1+(e:ℝ))^(2*d+3)*T n := by
  obtain ⟨m,C,hm,_,h⟩ := H.global_remainder d
  have ha := (M.cost (2*(d+1))).weaken (by omega : d+1 ≤ (2*(d+1)+1)/2)
  have hb := (M.cost (2*m)).weaken (by omega : d+1 ≤ (2*m+1)/2)
  refine ⟨_,(ha.plus hb).scale C,fun n hn e => ?_⟩
  have hp : Continuous (approximation A f e (2*d+1)) := by unfold approximation; fun_prop
  have he := M.dominate ((H.smooth e).continuousOn.sub hp.continuousOn) (h e) hn
  have hi := M.approximation_integrable f e (2*d+1) hn
  have hf : IntegrableOn (fun t => w n t * f e t) (Set.Ioi 0) := by
    have hh := Integrable.add he.1 hi
    change IntegrableOn (fun t => w n t * (f e t - approximation A f e (2*d+1) t)
      + w n t * approximation A f e (2*d+1) t) (Set.Ioi 0) at hh
    simpa only [mul_sub,sub_add_cancel] using hh
  rw [← M.approximation_expect f e (2*d+1) hn, expect, expect, ← integral_sub hf hi,
    mul_left_comm _ C,← mul_assoc]
  simpa only [expect, Pi.sub_apply, mul_sub] using he.2

end Law

end OddZeta.Asym.Ray
end

#lint+ docBlameThm
