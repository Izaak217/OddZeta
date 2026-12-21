module

import Batteries.Tactic.Lint
public import OddZeta.V3.CMRadicals
public import OddZeta.V3.LegendreGammaPair
public import OddZeta.V3.BetaMotionArray

import Mathlib.Tactic.FinCases

/-! # Two-way change of CM coefficient fields · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.CM

open Real Beta Legendre

/-- The two marked periods in the order quartic, cubic. -/
def periods : Fin 2 → ℂ := ![((halfBeta (1/4) / 2 : ℝ) : ℂ),((halfBeta (1/3) / 3 : ℝ) : ℂ)]

/-- The same two values as beta integrals. -/
theorem periods_beta :
    periods = ![Complex.betaIntegral (1/4) (1/2) / 2,Complex.betaIntegral (1/3) (1/2) / 3] := by
  have h4 := halfBeta_value (1/4) (by norm_num)
  have h3 := halfBeta_value (1/3) (by norm_num)
  push_cast at h4 h3
  simp only [periods,h4,h3,Complex.ofReal_div,Complex.ofReal_ofNat]

variable {B : IntermediateField ℚ ℂ}

/-- Rational power changes in a field containing pi. -/
theorem equations (hp : (π:ℂ) ∈ B) (a : Fin 2) :
    ∃ (m n : ℕ) (d : B), 0 < m ∧ 0 < n ∧ (d:ℂ) ≠ 0 ∧
      gammaPair a ^ m = (d:ℂ) * periods a ^ n := by
  have hn : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  fin_cases a
  · refine ⟨4,2,⟨8 * (π:ℂ),B.mul_mem (by exact_mod_cast B.natCast_mem 8) hp⟩,
      by decide,by decide,mul_ne_zero (by norm_num) hn,?_⟩
    have e := congrArg Complex.ofReal fourth_power
    push_cast at e
    simpa [gammaPair,periods] using e
  · refine ⟨18,6,⟨6912 * (π:ℂ)^6,B.mul_mem (by exact_mod_cast B.natCast_mem 6912)
      (B.pow_mem hp 6)⟩,by decide,by decide,mul_ne_zero (by norm_num) (pow_ne_zero 6 hn),?_⟩
    have e := congrArg Complex.ofReal third_power
    push_cast at e
    simpa [gammaPair,periods] using e

/-- The path coordinates are algebraic over the Gamma coordinates. -/
theorem period_algebraic (hp : (π:ℂ) ∈ B) :
    ∀ a, IsAlgebraic (generated B gammaPair) (periods a) := by
  intro a
  obtain ⟨m,n,d,_,hn,hd,h⟩ := equations hp a
  apply IsAlgebraic.of_pow hn
  rw [show periods a ^ n = gammaPair a ^ m / (d:ℂ) from
    (eq_div_iff hd).mpr ((mul_comm _ _).trans h.symm)]
  let U := generated B gammaPair
  have ht : (d:ℂ) ∈ U := U.algebraMap_mem d
  exact isAlgebraic_algebraMap
    (⟨_,U.div_mem (U.pow_mem (generated_mem B gammaPair a) m) ht⟩ : U)

/-- The reverse algebraic change of the coefficient field. -/
theorem gamma_algebraic (hp : (π:ℂ) ∈ B) :
    ∀ a, IsAlgebraic (generated B periods) (gammaPair a) := by
  intro a
  obtain ⟨m,n,d,hm,_,_,h⟩ := equations hp a
  apply IsAlgebraic.of_pow hm
  rw [h]
  let U := generated B periods
  have ht : (d:ℂ) ∈ U := U.algebraMap_mem d
  exact isAlgebraic_algebraMap
    (⟨_,U.mul_mem ht (U.pow_mem (generated_mem B periods a) n)⟩ : U)

end OddZeta.V3.CM

#lint+ docBlameThm
