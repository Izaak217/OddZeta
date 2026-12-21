module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchSeries
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixDepthSeries · v3.0.0

The actual depth-two series at an interior point and a differentiable
family of power series with linearly bounded coefficients.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Depth

open Filter Finset Topology Lerch

/-- The double sum B(x,a,b), with outer index m+1 and 1 ≤ n+1 < m+1. -/
def B (x : ℂ) (a b : ℕ) : ℂ :=
  ∑' m : ℕ, x^(m+1) / ((m:ℂ)+1)^a * ∑ n ∈ range m, 1 / ((n:ℂ)+1)^b

/-- The inner finite sum vanishes at the first outer index. -/
def harmonic (b m : ℕ) : ℂ := ∑ n ∈ range m, 1 / ((n:ℂ)+1)^b

/-- Positive-power series whose coefficients can be constant or inner sums. -/
def series (c : ℕ → ℂ) (a : ℕ) (x : ℂ) : ℂ :=
  ∑' m : ℕ, x^(m+1) / ((m:ℂ)+1)^a * c m

/-- The derivative series after cancellation of the factor m+1. -/
def lower (c : ℕ → ℂ) (a : ℕ) (x : ℂ) : ℂ :=
  ∑' m : ℕ, x^m / ((m:ℂ)+1)^a * c m

/-- Exactly the growth bound needed by the two families. -/
def Bounded (c : ℕ → ℂ) : Prop := ∀ m : ℕ, ‖c m‖ ≤ (m:ℝ)+1

/-- The absolute value of each denominator is at least one. -/
theorem denom (a n : ℕ) : 1 ≤ ‖((n:ℂ)+1)^a‖ := by
  rw [norm_pow,← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_add,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact one_le_pow₀ (by simp)

/-- The constant family is the classical polylogarithm. -/
theorem series_one (a : ℕ) (x : ℂ) : series (fun _ => 1) a x = li x a := by
  simp only [series,li,mul_one]

/-- The inner sums give precisely the actual double series. -/
theorem series_harmonic (a b : ℕ) (x : ℂ) : series (harmonic b) a x = B x a b := rfl

/-- The constant coefficients satisfy the growth bound. -/
theorem bounded_one : Bounded (fun _ => 1) := by
  intro m
  simp

/-- Absolute bounds on the finite harmonic sums without using asymptotics. -/
theorem bounded_harmonic (b : ℕ) : Bounded (harmonic b) := by
  intro m
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ range m, (1:ℝ) := sum_le_sum fun n _ => by
      rw [norm_div,norm_one]
      exact div_le_self zero_le_one (denom b n)
    _ ≤ _ := by simp

variable {c : ℕ → ℂ} {x : ℂ} {r : ℝ}

/-- Absolute convergence of the geometric majorant on every smaller disk. -/
theorem majorant (hr : 0 ≤ r) (hr' : r < 1) :
    Summable (fun n : ℕ => ((n:ℝ)+1)*r^n) := by
  have ht : ‖r‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_nonneg hr]
  simpa only [add_mul,one_mul,pow_one] using
    (summable_pow_mul_geometric_of_norm_lt_one 1 ht).add
      (summable_geometric_of_norm_lt_one ht)

/-- The common bound for the canceled derivative terms. -/
theorem Bounded.bound (hc : Bounded c) (hx : ‖x‖ ≤ r) (a n : ℕ) :
    ‖x^n / ((n:ℂ)+1)^a * c n‖ ≤ ((n:ℝ)+1)*r^n := by
  rw [norm_mul,norm_div,norm_pow,mul_comm _ (r^n)]
  exact mul_le_mul ((div_le_self (by positivity) (denom a n)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hx n)) (hc _) (norm_nonneg _)
    (pow_nonneg ((norm_nonneg _).trans hx) _)

/-- The canceled derivative series is absolutely summable. -/
theorem Bounded.summable_lower (hc : Bounded c) (hx : ‖x‖ < 1) (a : ℕ) :
    Summable (fun n : ℕ => x^n / ((n:ℂ)+1)^a * c n) :=
  Summable.of_norm_bounded (majorant (norm_nonneg x) hx) fun n => hc.bound le_rfl a n

/-- The original series is absolutely summable, including on a complex loop. -/
theorem Bounded.summable_series (hc : Bounded c) (hx : ‖x‖ < 1) (a : ℕ) :
    Summable (fun n : ℕ => x^(n+1) / ((n:ℂ)+1)^a * c n) := by
  simpa only [pow_succ',mul_div_assoc,mul_assoc] using (hc.summable_lower hx a).mul_left x

/-- Differentiation on a smaller open disk with a uniform summable majorant. -/
theorem Bounded.derivative (hc : Bounded c) (hx : ‖x‖ < 1) (a : ℕ) :
    HasDerivAt (series c (a+1)) (lower c a x) x := by
  obtain ⟨r,h₁,h₂⟩ := exists_between hx
  have hr := (norm_nonneg _).trans h₁.le
  have hx' : x ∈ Metric.ball (0:ℂ) r := by rwa [Metric.mem_ball,dist_zero_right]
  let f (n : ℕ) (z : ℂ) := z^(n+1) / ((n:ℂ)+1)^(a+1) * c n
  let g (n : ℕ) (z : ℂ) := z^n / ((n:ℂ)+1)^a * c n
  have hd (n : ℕ) (z : ℂ) (_hz : z ∈ Metric.ball (0:ℂ) r) :
      HasDerivAt (f n) (g n z) z := by
    have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    convert (((hasDerivAt_pow (n+1) z).div_const (((n:ℂ)+1)^(a+1))).mul_const (c n)) using 1
    dsimp only [g]
    rw [Nat.add_sub_cancel,Nat.cast_add_one,pow_succ ((n:ℂ)+1)]
    field_simp
  refine hasDerivAt_tsum_of_isPreconnected (majorant hr h₂) Metric.isOpen_ball
    (convex_ball (0:ℂ) r).isPreconnected hd ?_ hx' (hc.summable_series hx (a+1)) hx'
  intro n z hz
  rw [Metric.mem_ball,dist_zero_right] at hz
  exact hc.bound hz.le a n

/-- Recover the original series by multiplying the derivative by z. -/
theorem lower_mul (c : ℕ → ℂ) (a : ℕ) (x : ℂ) :
    lower c a x * x = series c a x := by
  rw [lower,series,← tsum_mul_right]
  exact tsum_congr fun n => by rw [pow_succ]; ring

end OddZeta.V3.Depth
end

#lint+ docBlameThm
