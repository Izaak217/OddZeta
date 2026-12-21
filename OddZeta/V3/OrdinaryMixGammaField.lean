module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixRationalBeta
public import OddZeta.V3.GammaWeightBeta
public import OddZeta.V3.CMPeriods
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixGammaField · v3.0.0

Complete beta periods and the required Gamma powers as actual members
of the curve-period field, using finite products and division.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace BetaCover

open GammaWeight
open scoped Classical

variable {N : ℕ}

/-- Every complete beta slot of the rational Gamma comparison is a literal
curve period, with no algebraic-closure step on the output field. -/
theorem slot_mem (a : Num N) : GammaWeight.beta a ∈ curvePeriodField := by
  have hn := (pos a).trans (GammaWeight.lt a)
  simpa only [GammaWeight.beta,Nat.cast_one] using beta_mem hn Nat.one_pos (pos a)

/-- The N-th power at every numerator, including imprimitive fractions.
This is a field-membership result and does not take arbitrary roots in
the curve-period field. -/
theorem gamma_power (a : Num N) : GammaWeight.gamma a ^ N ∈ curvePeriodField := by
  have hn := (pos a).trans (GammaWeight.lt a)
  have hh := fraction_pos Nat.one_pos hn
  rw [Nat.cast_one] at hh
  have h₀ := Complex.Gamma_ne_zero_of_re_pos hh
  have h₁ := gamma_ne_zero a
  let d := ∏ j : Num N, if j.val < a.val then GammaWeight.beta j else 1
  have hd : d ∈ curvePeriodField := by
    refine curvePeriodField.prod_mem fun j _ => ?_
    split
    · exact slot_mem j
    · exact curvePeriodField.one_mem
  have he : GammaWeight.gamma a = Complex.Gamma (1/N)^a.val / d := by
    unfold d
    rw [initial_beta]
    field_simp
  rw [he,div_pow,← pow_mul,mul_comm a.val N,pow_mul,← all_beta hn]
  exact curvePeriodField.div_mem
    (pow_mem (curvePeriodField.prod_mem fun j _ => slot_mem j) _) (pow_mem hd _)

/-- Membership of the normalized entry used in the Hodge-weight calculation. -/
theorem normalized (a : Num N) : GammaWeight.Y a ∈ curvePeriodField := by
  rw [GammaWeight.Y,mul_comm 2 N,pow_mul]
  exact curvePeriodField.div_mem (pow_mem (gamma_power a) _) (pow_mem tau_mem _)

/-- Specialization to unit numerators at every denominator above one. -/
theorem gamma_reciprocal (hN : 1 < N) :
    Complex.Gamma (1/N) ^ N ∈ curvePeriodField := by
  rw [← all_beta (zero_lt_one.trans hN)]
  exact curvePeriodField.prod_mem fun j _ => slot_mem j

/-- The two concrete powers used by the real-coordinate proposition. -/
theorem gamma_pair :
    Complex.Gamma (1/3) ^ 3 ∈ curvePeriodField ∧
    Complex.Gamma (1/4) ^ 4 ∈ curvePeriodField := by
  exact ⟨by simpa only [Nat.cast_ofNat] using gamma_reciprocal (show 1 < 3 by decide),
    by simpa only [Nat.cast_ofNat] using gamma_reciprocal (show 1 < 4 by decide)⟩

/-- The actual quartic and cubic CM periods in the established order. -/
theorem cm (i : Fin 2) : CM.periods i ∈ curvePeriodField := by
  rw [CM.periods_beta]
  fin_cases i
  · change Complex.betaIntegral (1/4) (1/2) / 2 ∈ curvePeriodField
    refine curvePeriodField.div_mem ?_ (by norm_num)
    simpa only [Nat.cast_one,Nat.cast_ofNat] using beta_mem_mixed
      (show 0 < 4 by decide) (show 0 < 2 by decide) Nat.one_pos Nat.one_pos
  · change Complex.betaIntegral (1/3) (1/2) / 3 ∈ curvePeriodField
    refine curvePeriodField.div_mem ?_ (by norm_num)
    simpa only [Nat.cast_one,Nat.cast_ofNat] using beta_mem_mixed
      (show 0 < 3 by decide) (show 0 < 2 by decide) Nat.one_pos Nat.one_pos

end BetaCover

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
