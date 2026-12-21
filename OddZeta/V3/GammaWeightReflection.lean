module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightPeriods
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The terminal Fermat period and the Tate period · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical

variable {N : ℕ}

/-- Euler's reflection formula in the final beta slot. -/
theorem beta_reflection (hN : 2 ≤ N) :
    beta (last hN) = (Real.pi : ℂ) / Complex.sin (Real.pi * (1 / (N : ℂ))) := by
  have hn : 0 < N := by omega
  have h : ((N-1 : ℕ) : ℂ) / N = 1 - 1 / (N : ℂ) := by
    rw [Nat.cast_sub hn,Nat.cast_one,sub_div,div_self (Nat.cast_ne_zero.mpr hn.ne')]
  change term N (N-1) = _
  rw [term_eq hn (by omega),h,Nat.sub_add_cancel hn,
    div_self (Nat.cast_ne_zero.mpr hn.ne'),Complex.Gamma_one,div_one,
    Complex.Gamma_mul_Gamma_one_sub]

/-- The exponential at a half-turn divided by a positive integer is algebraic. -/
theorem half_root (hN : 0 < N) :
    Complex.exp (Real.pi * (1 / (N : ℂ)) * Complex.I) ∈ AlgNumbers := by
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow hN
  rw [← Complex.exp_nat_mul,show (N : ℂ) * (Real.pi * (1 / (N : ℂ)) * Complex.I) =
    Real.pi * Complex.I by have := (Nat.cast_ne_zero.mpr hN.ne' : (N : ℂ) ≠ 0); field_simp,
    Complex.exp_pi_mul_I]
  exact isAlgebraic_one.neg

/-- The ratio of the terminal beta slot to the Tate period is a nonzero
algebraic number. No choice of a square root of the Tate period is needed. -/
theorem beta_last (hN : 2 ≤ N) :
    ∃ c : AlgNumbers, c ≠ 0 ∧ beta (last hN) = (c : ℂ) * tau := by
  let z := Real.pi * (1 / (N : ℂ))
  have hi : Complex.I ∈ AlgNumbers := by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (show 0 < 2 by decide)
    rw [Complex.I_sq]
    exact isAlgebraic_one.neg
  have hs : Complex.sin z ∈ AlgNumbers := by
    have h := half_root (show 0 < N by omega)
    rw [Complex.sin,neg_mul,Complex.exp_neg]
    exact AlgNumbers.div_mem (AlgNumbers.mul_mem
      (AlgNumbers.sub_mem (AlgNumbers.inv_mem h) h) hi) (by norm_num)
  have hm : 2 * Complex.I * Complex.sin z ∈ AlgNumbers :=
    AlgNumbers.mul_mem (AlgNumbers.mul_mem (by norm_num) hi) hs
  let c : AlgNumbers := ⟨(2 * Complex.I * Complex.sin z)⁻¹, AlgNumbers.inv_mem hm⟩
  have he : beta (last hN) = (c : ℂ) * tau := by
    rw [beta_reflection hN,tau]
    change (Real.pi : ℂ) / Complex.sin z =
      (2 * Complex.I * Complex.sin z)⁻¹ * (2 * Real.pi * Complex.I)
    rw [inv_mul_eq_div,show 2 * (Real.pi : ℂ) * Complex.I =
      2 * Complex.I * Real.pi by ring,mul_div_mul_left _ _
        (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
  refine ⟨c,?_,he⟩
  intro hc
  apply beta_ne_zero (last hN)
  rw [he,hc]
  simp

end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
