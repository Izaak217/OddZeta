module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEndsSeries
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEndsTangent · v3.0.0

The cotangent test in the odd degree chart at infinity recovers
a unit linear term from the pullback on the high primitive differential.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Ends

variable {p q l d : ℕ} {A : Type*}


open WithZero PowerSeries Finset

variable {K : Type*} [Field K] {a u : PowerSeries K} {N : ℕ}

/-- The inverse abscissa has leading term minus the square of
the parameter on the odd-degree chart. -/
theorem chart_coeff (hd : 0 < d) (hu : u = (u^d-1) * X^2) :
    constantCoeff u = 0 ∧ coeff 2 u = -1 := by
  have h0 : constantCoeff u = 0 := by
    rw [hu]
    simp
  refine ⟨h0,?_⟩
  have he : coeff 2 u = coeff 0 (u^d-1) := by
    exact (congrArg (coeff 2) hu).trans (coeff_mul_X_pow (u^d-1) 2 0)
  rw [he,coeff_zero_eq_constantCoeff_apply,map_sub,map_pow,h0,zero_pow hd.ne',
    map_one,zero_sub]

/-- In the parameter T=x^((d-1)/2)/y the differential pulled back
from the primitive factor equals −d T du/u with u=1/x. The constant
coefficient is consequently −2d. -/
theorem tangent (hd : 0 < d) (hu : u = (u^d-1) * X^2)
    (ha : a*u = C (-(d:K)) * derivative u * X) :
    constantCoeff a = -2*(d:K) := by
  obtain ⟨h0,h2⟩ := chart_coeff hd hu
  have hl : coeff 2 (a*u) = -constantCoeff a := by
    rw [hu,← mul_assoc,coeff_mul_X_pow (a*(u^d-1)) 2 0,
      coeff_zero_eq_constantCoeff_apply,map_mul,map_sub,map_pow,h0,zero_pow hd.ne',map_one]
    ring
  have hr : coeff 2 (a*u) = (d:K)*2 := by
    rw [ha]
    have he : coeff 2 (C (-(d:K)) * derivative u * X) =
        coeff 1 (C (-(d:K)) * derivative u) := by
      simpa only [pow_one] using coeff_mul_X_pow (C (-(d:K)) * derivative u) 1 1
    rw [he,coeff_C_mul,coeff_derivative,h2]
    push_cast
    ring
  rw [hl] at hr
  exact neg_injective (hr.trans (by ring))

/-- A unit pullback of an integral invariant form implies a unit
linear term in some formal coordinate of the projected Abel map. -/
theorem unit_coordinate (v : Valuation K ℤᵐ⁰) (hd : 0 < d)
    (hd' : v d = 1) (h2 : v (2:K) = 1) (hu : u = (u^d-1) * X^2)
    (z b : Fin N → PowerSeries K)
    (hb : ∀ i, v (constantCoeff (b i)) ≤ 1) (hz : ∀ i, v (coeff 1 (z i)) ≤ 1)
    (ha : (∑ i, b i * derivative (z i))*u = C (-(d:K)) * derivative u * X) :
    ∃ i, v (coeff 1 (z i)) = 1 := by
  have he := tangent hd hu ha
  have hval : v (∑ i, constantCoeff (b i) * coeff 1 (z i)) = 1 := by
    have hder (i) : constantCoeff (derivative (z i)) = coeff 1 (z i) := by
      rw [← coeff_zero_eq_constantCoeff_apply,coeff_derivative]
      simp
    simp only [map_sum,map_mul,hder] at he
    rw [he,map_mul,v.map_neg,h2,hd',one_mul]
  by_contra! h
  have hlt : v (∑ i, constantCoeff (b i) * coeff 1 (z i)) < 1 := by
    apply v.map_sum_lt one_ne_zero
    intro i _
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (hb i)).trans_lt (lt_of_le_of_ne (hz i) (h i))
  exact hlt.ne hval


end OddZeta.V3.Beta.Ends

#lint+ docBlameThm
