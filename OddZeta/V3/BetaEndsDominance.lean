module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEndsSeries
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEndsDominance · v3.0.0

The first coordinate of minimal additive order cannot be killed
by a unit or one multiplication by the residue characteristic.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Ends

variable {p q l d : ℕ} {A : Type*}


open WithZero PowerSeries Finset

variable {K : Type*} [Field K] {v : Valuation K ℤᵐ⁰} {x a b c r : K}

/-- The linear term dominates the low-degree terms and the tail. -/
theorem dominates (hr : 0 < v r) (hlt : v r < 1)
    (ha : exp (-2:ℤ) ≤ v a) (hb : v b ≤ v a) (hc : v c ≤ v a)
    (he : v (x - (a*r + b*r^2 + c*r^3)) ≤ v r ^ 4) : v x = v a * v r := by
  have ha' := lt_of_lt_of_le exp_pos ha
  have small (d : K) (hd : v d ≤ v a) (n : ℕ) (hn : 1 < n) : v (d*r^n) < v a * v r := by
    rw [map_mul,map_pow]
    exact (mul_le_mul_of_nonneg_right hd zero_le).trans_lt
      (mul_lt_mul_of_pos_left (pow_lt_self_of_lt_one₀ hr hlt hn) ha')
  have h1 : v (a*r+b*r^2) = v a * v r := by
    rw [v.map_add_eq_of_lt_left (show v (b*r^2) < v (a*r) from by
      rw [map_mul v a r]
      exact small b hb 2 (by decide)),map_mul]
  have h2 : v (a*r+b*r^2+c*r^3) = v a * v r := by
    rw [v.map_add_eq_of_lt_left (show v (c*r^3) < v (a*r+b*r^2) from by
      rw [h1]
      exact small c hc 3 (by decide)),h1]
  have h3 : v (x - (a*r + b*r^2 + c*r^3)) < v (a*r+b*r^2+c*r^3) := by
    rw [h2]
    exact he.trans_lt (fourth_lt hr hlt ha)
  simpa only [sub_add_cancel,h2] using v.map_add_eq_of_lt_right h3

/-- Order of a normalized ray after multiplication by p or by any
integer prime to p. The valuation assumptions imply the estimates for
the first four coefficients. -/
theorem multiplication_order {f g : PowerSeries K} (hr : 0 < v r) (hlt : v r < 1)
    (ha : exp (-2:ℤ) ≤ v a) (h2 : v (2:K) = 1) (h3 : v (3:K) = 1)
    (hf : coeff 0 f = 0) (hd : derivative f = C a * g)
    (hg : coeff 0 g = 1) (hi : ∀ i, v (coeff i g) ≤ 1)
    (he : Evaluates v f r x) : v x = v a * v r := by
  have hb := coeff_bound (i := 1) hd hi (by simpa using h2)
  have hc := coeff_bound (i := 2) hd hi (by simpa using h3)
  refine dominates hr hlt ha hb hc ?_
  have h := he 4
  norm_num [sum_range_succ,hf,linear_coeff hd hg] at h
  exact h


end OddZeta.V3.Beta.Ends

#lint+ docBlameThm
