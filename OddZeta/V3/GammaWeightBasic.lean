module

import Batteries.Tactic.Lint
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import OddZeta.BettiRows
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The integral odd Gamma weights and the normalized periods · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical

/-- Every numerator strictly between zero and the level, including the
imprimitive fractions. -/
abbrev Num (N : ℕ) := ↥(Finset.Ico 1 N)

variable {N : ℕ}

/-- Each numerator is positive. -/
theorem pos (a : Num N) : 0 < a.val := (mem_Ico.mp a.property).1

/-- Each numerator is strictly below the level. -/
theorem lt (a : Num N) : a.val < N := (mem_Ico.mp a.property).2

/-- The last numerator is the reflection slot. -/
def last (hN : 2 ≤ N) : Num N := ⟨N-1,mem_Ico.mpr ⟨by omega,by omega⟩⟩

/-- The exponents of the complete beta periods in the Laurent expression. -/
def exponent (a j : Num N) : ℤ :=
  2 * (a.val : ℤ) - if j.val < a.val then 2 * (N : ℤ) else 0

/-- The Gamma period at the actual rational point. -/
def gamma (a : Num N) : ℂ := Complex.Gamma ((a.val : ℂ) / N)

/-- The beta period including the terminal Tate slot. -/
def beta (j : Num N) : ℂ := Complex.betaIntegral (1 / N) ((j.val : ℂ) / N)

/-- The Tate-normalized even power of the Gamma period. -/
def Y (a : Num N) : ℂ := gamma a ^ (2 * N) / tau ^ N

variable [NeZero N]

/-- The integral odd weight, evaluated on the Galois conjugate indexed by a unit. -/
def H (a : Num N) (u : (ZMod N)ˣ) : ℤ :=
  (N : ℤ) - 2 * (((u : ZMod N) * a.val).val : ℤ)

/-- The column of rational weights for the rank statement. -/
def weight (a : Num N) (u : (ZMod N)ˣ) : ℚ := H a u

/-- The Hodge indicator of the complete beta period. Equality occurs
precisely at the terminal Tate slot. -/
def b (j : Num N) (u : (ZMod N)ˣ) : ℤ :=
  if (u : ZMod N).val + ((u : ZMod N) * j.val).val ≤ N then 1 else 0

end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
