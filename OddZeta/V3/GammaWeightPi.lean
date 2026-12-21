module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightMonomials
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The precise power of pi for a vanishing Gamma symbol · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


open OddZeta.V3.GammaWeight.Dist

variable {N : ℕ} {ι : Type} [Fintype ι]

/-- The signed Gamma monomial is nonzero, including at negative powers. -/
theorem monomial_ne (a : ι → Num N) (e : ι → ℤ) :
    monomial a e ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ ↦ zpow_ne_zero _ (gamma_ne_zero _)

/-- A vanishing weight makes the unsquared Gamma monomial algebraic
after division by the signed power of the positive square root of pi. -/
theorem monomial_pi_mem [NeZero N] (a : ι → Num N) (e : ι → ℤ)
    (he : monomialWeight a e = 0) :
    monomial a e / (Real.sqrt Real.pi : ℂ) ^ (∑ i, e i) ∈ AlgNumbers := by
  have h := log_relation a (fun i ↦ (e i : ℚ)) he
  change Complex.exp (monomialLog a e : ℂ) ∈ AlgNumbers at h
  rw [monomial_exp,mul_zpow,div_mul_eq_div_div] at h
  have h2 : (2 : ℂ) ^ (∑ i, e i) ∈ AlgNumbers :=
    AlgNumbers.toSubfield.zpow_mem (by norm_num) _
  have hsq : (Real.sqrt Real.pi : ℂ)^2 = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt Real.pi_pos.le]
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  apply mem_algebraicClosure_iff.mp
  have hs (x : ℂ) (b : ℤ) : (x ^ b)^2 = (x^2)^b := by
    rw [← zpow_natCast,← zpow_mul,mul_comm b,zpow_mul,zpow_natCast]
  rw [div_pow,hs,hsq]
  have hh := AlgNumbers.mul_mem h h2
  rw [div_right_comm,div_mul_cancel₀ _ (zpow_ne_zero _ two_ne_zero)] at hh
  exact hh

/-- Exact nonzero algebraic multiplier times pi to half the signed weight
of the arguments. The exponent notation avoids complex branch choices. -/
theorem monomial_pi [NeZero N] (a : ι → Num N) (e : ι → ℤ)
    (he : monomialWeight a e = 0) :
    ∃ c : ℂ, c ∈ AlgNumbers ∧ c ≠ 0 ∧
      monomial a e = c * (Real.sqrt Real.pi : ℂ) ^ (∑ i, e i) := by
  have hn : (Real.sqrt Real.pi : ℂ) ^ (∑ i, e i) ≠ 0 := zpow_ne_zero _
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 Real.pi_pos).ne')
  exact ⟨_,monomial_pi_mem a e he,div_ne_zero (monomial_ne a e) hn,(div_mul_cancel₀ _ hn).symm⟩

end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
