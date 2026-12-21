module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightGaussComplete
public import OddZeta.V3.GammaWeightReflection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rational logarithms of algebraic constants and the reflection law · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Dist

open Character.Distribution

/-- Real logarithms whose exponentials are algebraic form a rational space.
The root step is valid because the algebraic numbers are algebraically closed. -/
def logs : Submodule ℚ ℝ where
  carrier := {x | Complex.exp (x : ℂ) ∈ AlgNumbers}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change Complex.exp ((x+y : ℝ) : ℂ) ∈ AlgNumbers
    rw [Complex.ofReal_add,Complex.exp_add]
    exact AlgNumbers.mul_mem hx hy
  smul_mem' := by
    intro q x hx
    change Complex.exp ((q • x : ℝ) : ℂ) ∈ AlgNumbers
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (Nat.pos_of_ne_zero q.den_ne_zero)
    rw [← Complex.exp_nat_mul,Rat.smul_def,Complex.ofReal_mul,Complex.ofReal_ratCast,
      ← mul_assoc,mul_comm (q.den : ℂ),Rat.cast_def,div_mul_cancel₀ _ (by exact_mod_cast q.den_ne_zero),Complex.exp_int_mul]
    exact mem_algebraicClosure_iff.mp (AlgNumbers.toSubfield.zpow_mem hx q.num)

/-- The ordinary logarithm of every positive natural number is old. -/
theorem log_nat {n : ℕ} (h : 0 < n) : Real.log n ∈ logs := by
  change Complex.exp (Real.log (n : ℝ) : ℂ) ∈ AlgNumbers
  rw [← Complex.ofReal_exp,Real.exp_log (show 0 < (n : ℝ) by positivity),
    Complex.ofReal_natCast]
  exact natCast_mem _ _

/-- The imaginary unit is algebraic, including its chosen sign. -/
theorem I_mem : Complex.I ∈ AlgNumbers := by
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow (show 0 < 2 by decide)
  rw [Complex.I_sq]
  exact isAlgebraic_one.neg

/-- All the sine factors occurring in Euler reflection are algebraic. -/
theorem sin_mem {n : ℕ} (hn : 0 < n) (a : ℕ) :
    Complex.sin (Real.pi * ((a : ℂ)/n)) ∈ AlgNumbers := by
  let z := Real.pi * ((a : ℂ)/n)
  have h : Complex.exp (z * Complex.I) ∈ AlgNumbers := by
    rw [show z * Complex.I =
      a * (Real.pi * (1/(n : ℂ)) * Complex.I) by unfold z; ring,
      Complex.exp_nat_mul]
    exact AlgNumbers.pow_mem (half_root hn) a
  rw [Complex.sin,neg_mul,Complex.exp_neg]
  exact AlgNumbers.div_mem (AlgNumbers.mul_mem
    (AlgNumbers.sub_mem (AlgNumbers.inv_mem h) h) I_mem) (by norm_num)

/-- Twice the centered logarithm. The positive real normalization avoids
all choices of complex logarithm and of fractional Tate powers. -/
def centeredLog (s : ℝ) : ℝ := 2 * Real.log (Real.Gamma s) - Real.log (2*Real.pi)

/-- The normalized real exponential is the Gamma square divided by two pi. -/
theorem exp_centered {s : ℝ} (h : 0 < s) :
    Complex.exp (centeredLog s : ℂ) =
      Complex.Gamma s ^ 2 / (2 * (Real.pi : ℂ)) := by
  rw [← Complex.ofReal_exp,centeredLog,Real.exp_sub,two_mul,Real.exp_add,
    Real.exp_log (Real.Gamma_pos_of_pos h),Real.exp_log (by positivity),← pow_two,
    Complex.ofReal_div,Complex.ofReal_pow,Complex.Gamma_ofReal,
    Complex.ofReal_mul,Complex.ofReal_ofNat]

/-- Reflection holds modulo algebraic logarithms for every numerator,
including the imprimitive and self-complementary ones. -/
theorem reflection {n : ℕ} (a : Num n) :
    centeredLog ((a.val : ℝ)/n) + centeredLog (1 - (a.val : ℝ)/n) ∈ logs := by
  have ha := pos a
  have hn := ha.trans (lt a)
  have hp : 0 < (a.val : ℝ)/n := by positivity
  have hl : (a.val : ℝ)/n < 1 :=
    (div_lt_one (by positivity)).mpr (by exact_mod_cast lt a)
  change Complex.exp (((centeredLog ((a.val : ℝ)/n) + centeredLog (1 - (a.val : ℝ)/n)) : ℝ) : ℂ) ∈ AlgNumbers
  rw [Complex.ofReal_add,Complex.exp_add,exp_centered hp,exp_centered (sub_pos.mpr hl),
    Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_natCast,div_mul_div_comm,← mul_pow,Complex.Gamma_mul_Gamma_one_sub,
    ← pow_two,← div_pow,div_right_comm]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [mul_comm (2 : ℂ),div_mul_eq_div_div,div_self hπ]
  exact AlgNumbers.pow_mem (AlgNumbers.div_mem
    (AlgNumbers.div_mem (one_mem _) (by norm_num)) (sin_mem hn a.val)) 2

end Dist


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
