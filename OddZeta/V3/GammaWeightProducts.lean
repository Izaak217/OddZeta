module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightAnnihilator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Vanishing integral weight gives an algebraic Gamma monomial · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


open OddZeta.V3.GammaWeight.Dist

variable {N : ℕ} [NeZero N] {ι : Type} [Fintype ι]

/-- Squared Gamma with its Tate normalization before taking the N-th power. -/
def normalizedGamma (a : Num N) : ℂ := gamma a ^ 2 / tau

omit [NeZero N] in
/-- Squaring eliminates sign choices. The remaining normalization is an
algebraic factor, the reciprocal imaginary unit. -/
theorem normalizedGamma_exp (a : Num N) :
    normalizedGamma a =
      Complex.exp (centeredLog ((a.val : ℝ)/N) : ℂ) * Complex.I⁻¹ := by
  have ha := pos a
  have hn := ha.trans (lt a)
  rw [exp_centered (by positivity),Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_natCast,normalizedGamma,gamma,tau,div_mul_eq_div_div,div_eq_mul_inv _ Complex.I]

omit [NeZero N] in
/-- The two normalizations differ by an integral power. -/
theorem Y_normalized (a : Num N) : Y a = normalizedGamma a ^ N := by
  rw [Y,normalizedGamma,div_pow,← pow_mul]

/-- The vanishing-weight implication holds already at the square level,
for any signed list and with every repeated label retained. -/
theorem normalized_product_algebraic (a : ι → Num N) (e : ι → ℤ)
    (he : ∑ i, (e i : ℚ) • weight (a i) = 0) :
    (∏ i, normalizedGamma (a i) ^ e i) ∈ AlgNumbers := by
  have h := log_relation a (fun i ↦ (e i : ℚ)) he
  change Complex.exp ((∑ i, (e i : ℚ) • centeredLog (((a i).val : ℝ)/N) : ℝ) : ℂ) ∈
    AlgNumbers at h
  rw [Complex.ofReal_sum,Complex.exp_sum] at h
  simp only [Rat.smul_def,Rat.cast_intCast,Complex.ofReal_mul,
    Complex.ofReal_intCast,Complex.exp_int_mul] at h
  simp only [normalizedGamma_exp,mul_zpow,prod_mul_distrib]
  exact AlgNumbers.mul_mem h
    (prod_mem (fun i _ ↦ AlgNumbers.toSubfield.zpow_mem (AlgNumbers.inv_mem I_mem) (e i)))

/-- Any signed product of the actual normalized Gamma periods with
zero total weight is algebraic over the rationals. -/
theorem product_algebraic (a : ι → Num N) (e : ι → ℤ)
    (he : ∑ i, (e i : ℚ) • weight (a i) = 0) :
    (∏ i, Y (a i) ^ e i) ∈ AlgNumbers := by
  have h := AlgNumbers.pow_mem (normalized_product_algebraic a e he) N
  rw [zpow_natCast,← prod_pow] at h
  simp only [Y_normalized]
  simpa only [← zpow_natCast,← zpow_mul,mul_comm (N : ℤ)] using h


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
