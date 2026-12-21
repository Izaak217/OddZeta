module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixSqrtTwo
public import OddZeta.V3.OrdinaryMixInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixSigned · v3.0.0

Negative algebraic ordinary slope whose first denominator bracket contains zero.
-/

@[expose] public section

section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace AlgebraicExample

open OddZeta.V3.OrdinaryMix.Bracket

/-- This expression has negative value. Its first denominator bracket
contains zero, so the evaluator must refine before inversion. -/
def negativeStream : Bracket.Stream :=
  Bracket.inv (Bracket.add (rat 1) (Bracket.neg (read sqrtTwo)))

/-- A single initial division would have been unjustified. -/
theorem negative_initial_invalid : (negativeStream 0).valid = false := by decide +kernel

/-- The actual denominator is nonzero and the stream converges. -/
theorem negative_converges : Converges negativeStream (1-Real.sqrt 2)⁻¹ := by
  have hn : 1-Real.sqrt 2 ≠ 0 := sub_ne_zero.mpr irrational_sqrt_two.ne_one.symm
  have h₁ : Converges (rat 1) 1 := by simpa only [Rat.cast_one] using rat_converges 1
  rw [sub_eq_add_neg] at hn ⊢
  exact (h₁.add (read_converges sqrtTwo_brackets).neg).inv hn

/-- The certified nonzero-denominator search, evaluated with rational
arithmetic on both sides of zero. -/
def negative : Enclosure :=
  Bracket.refine negativeStream negative_converges.terminates

/-- A signed algebraic irrational with a proved enclosure algorithm. -/
theorem negative_brackets : Brackets (-(Real.sqrt 2 + 1)) negative := by
  have he : -(Real.sqrt 2 + 1) = (1-Real.sqrt 2)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [he]
  exact negative_converges.brackets

/-- The same approximation theorem applies with the negative coefficient. -/
theorem negative_inputs :
    Periods (fun _ : Unit => .inr (-(Real.sqrt 2 + 1))) ∧
    InitialLI (fun _ : Unit => .inr (-(Real.sqrt 2 + 1))) ∧
    Encloses (fun _ : Unit => .inr (-(Real.sqrt 2 + 1))) (fun _ => negative) := by
  refine ⟨?_,singleton_iff.mpr (by
    simpa only [Rat.cast_one] using (irrational_sqrt_two.add_ratCast 1).neg),?_⟩
  · rintro _ _ he
    cases he
    rw [Complex.ofReal_neg,Complex.ofReal_add,Complex.ofReal_one]
    exact curvePeriodField.neg_mem (curvePeriodField.add_mem sqrtTwo_mem curvePeriodField.one_mem)
  · rintro _ _ he
    cases he
    exact negative_brackets

end AlgebraicExample

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
