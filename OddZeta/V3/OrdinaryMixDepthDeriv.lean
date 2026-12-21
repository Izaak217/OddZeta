module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixDepthSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixDepthDeriv · v3.0.0

Differential recurrences for the interior classical polylogarithm and
double series, including their regular values at zero.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Depth

open Filter Finset Topology Lerch

variable {x : ℂ}

/-- The defining double series is absolutely convergent throughout the open disk. -/
theorem summable_B (hx : ‖x‖ < 1) (a b : ℕ) :
    Summable (fun m : ℕ => x^(m+1) / ((m:ℂ)+1)^a * ∑ n ∈ range m, 1 / ((n:ℂ)+1)^b) :=
  (bounded_harmonic b).summable_series hx a

/-- Cauchy's product gives the differential with the second F letter. -/
theorem harmonic_lower (hx : ‖x‖ < 1) (b : ℕ) :
    lower (harmonic b) 0 x = li x b * (1-x)⁻¹ := by
  have h := (bounded_harmonic b).summable_lower hx 0
  rw [lower,h.tsum_eq_zero_add,← tsum_geometric_of_norm_lt_one hx,li,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (summable_li hx b).norm
      (summable_geometric_of_norm_lt_one hx).norm]
  have h₀ : harmonic b 0 = 0 := by simp [harmonic]
  rw [h₀,mul_zero,zero_add]
  apply tsum_congr
  intro m
  rw [pow_zero,div_one,harmonic,mul_sum]
  refine sum_congr rfl fun n hn => ?_
  have hl : n ≤ m := Nat.le_of_lt_succ (mem_range.mp hn)
  rw [show m+1 = (n+1) + (m-n) by omega,pow_add]
  ring

/-- The regular first differential, valid even at x = 0. -/
theorem li_deriv_one (hx : ‖x‖ < 1) : HasDerivAt (fun z => li z 1) (1-x)⁻¹ x := by
  have hd := bounded_one.derivative hx 0
  rw [show lower (fun _ => 1) 0 x = (1-x)⁻¹ by
    simpa only [lower,pow_zero,div_one,mul_one] using tsum_geometric_of_norm_lt_one hx] at hd
  simpa only [series_one] using (show HasDerivAt (fun z => series (fun _ => 1) (0+1) z)
    (1-x)⁻¹ x from hd)

/-- Any positive level differentiates by cancellation of its index. -/
theorem li_deriv (hx : ‖x‖ < 1) (a : ℕ) :
    HasDerivAt (fun z => li z (a+1)) (lower (fun _ => 1) a x) x := by
  simpa only [series_one] using (show HasDerivAt (fun z => series (fun _ => 1) (a+1) z)
    (lower (fun _ => 1) a x) x from bounded_one.derivative hx a)

/-- The first outer level at any positive inner order. -/
theorem B_deriv_one (hx : ‖x‖ < 1) (b : ℕ) :
    HasDerivAt (fun z => B z 1 b) (li x b * (1-x)⁻¹) x := by
  rw [← harmonic_lower hx]
  exact (bounded_harmonic b).derivative hx 0

/-- Higher outer levels remove a Z from the end of the traversal word. -/
theorem B_deriv (hx : ‖x‖ < 1) (a b : ℕ) :
    HasDerivAt (fun z => B z (a+1) b) (lower (harmonic b) a x) x :=
  (bounded_harmonic b).derivative hx a

/-- The ordinary polylogarithm vanishes at the origin. -/
theorem li_zero (a : ℕ) : li 0 a = 0 := by rw [li_eq_mul_phi,zero_mul]

/-- The vanishing at the origin ensures the real recursion starts at a
regular point of the power series. -/
theorem B_zero (a b : ℕ) : B 0 a b = 0 := by
  rw [← series_harmonic,← lower_mul,mul_zero]

/-- Real arguments give real values by termwise conjugation. -/
theorem B_real (t : ℝ) (a b : ℕ) : ((B t a b).re:ℂ) = B t a b := by
  have he : starRingEnd ℂ (B t a b) = B t a b := by
    simp only [B,Complex.conj_tsum,map_mul,map_div₀,map_pow,map_sum,map_add,map_natCast,
      map_one,Complex.conj_ofReal]
  have h := Complex.add_conj (B t a b)
  rw [he,Complex.ofReal_mul,Complex.ofReal_ofNat] at h
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  rw [← h,two_mul]

end OddZeta.V3.Depth
end

#lint+ docBlameThm
