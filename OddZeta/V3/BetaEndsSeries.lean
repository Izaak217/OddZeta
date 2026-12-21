module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEndsParameter
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEndsSeries · v3.0.0

Formal rays of the reduction kernel, including the divisibility
argument from invariant differentials.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Ends

variable {p q l d : ℕ} {A : Type*}


open WithZero PowerSeries Finset

variable {K : Type*} [Field K] {v : Valuation K ℤᵐ⁰} {x y r : K}

/-- Evaluation through integral power series expressed by congruence
to each successive truncation at an element of the maximal ideal. -/
def Evaluates (v : Valuation K ℤᵐ⁰) (f : PowerSeries K) (r x : K) : Prop :=
  ∀ N : ℕ, v (x - ∑ i ∈ range N, coeff i f * r^i) ≤ v r ^ N

/-- The first omitted term of degree four is strictly smaller than
the leading term whenever the multiplier has additive order at most two. -/
theorem fourth_lt {u c : ℤᵐ⁰} (hu : 0 < u) (h : u < 1) (hc : exp (-2:ℤ) ≤ c) :
    u ^ 4 < c * u := by
  have he : WithZero.log u < 0 := by
    rw [← exp_lt_one_iff,exp_log hu.ne']
    exact h
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hc hu.le)
  rw [← exp_log hu.ne',← exp_nsmul,Int.nsmul_eq_mul,← exp_add,exp_lt_exp]
  omega

/-- A unit linear coefficient prevents the evaluated series from
vanishing. -/
theorem unit_rate {f : PowerSeries K} (he : Evaluates v f r x)
    (h0 : coeff 0 f = 0) (h1 : v (coeff 1 f) = 1)
    (hr : 0 < v r) (hlt : v r < 1) : v x = v r := by
  have h := he 2
  norm_num [sum_range_succ,h0] at h
  have hu : v (coeff 1 f * r) = v r := by rw [map_mul,h1,one_mul]
  have ht : v (x - coeff 1 f * r) < v (coeff 1 f * r) := by
    rw [hu]
    exact h.trans_lt (pow_lt_self_of_lt_one₀ hr hlt (by decide))
  simpa only [sub_add_cancel,hu] using v.map_add_eq_of_lt_right ht

/-- Divisibility of the coefficients of degree not divisible by p
follows directly from the pullback identity for differentials. -/
theorem coeff_bound {f g : PowerSeries K} {i : ℕ}
    (hd : derivative f = C x * g) (hg : ∀ i, v (coeff i g) ≤ 1)
    (hi : v ((i+1:ℕ):K) = 1) : v (coeff (i+1) f) ≤ v x := by
  have h := congrArg (coeff i) hd
  rw [coeff_derivative,coeff_C_mul,← Nat.cast_add_one] at h
  have hv := congrArg v h
  rw [map_mul,map_mul,hi,mul_one] at hv
  rw [hv]
  exact mul_le_of_le_one_right zero_le (hg i)

/-- The linear coefficient equals the multiplier on a ray normalized
by its chosen coordinate. -/
theorem linear_coeff {f g : PowerSeries K} (hd : derivative f = C x * g)
    (hg : coeff 0 g = 1) : coeff 1 f = x := by
  have h := congrArg (coeff 0) hd
  rw [coeff_derivative,coeff_C_mul,hg] at h
  simpa using h


end OddZeta.V3.Beta.Ends

#lint+ docBlameThm
