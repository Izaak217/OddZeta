module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixSamples
public import OddZeta.V3.OrdinaryMixMonomials
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixZeta · v3.0.0

The two mixed lists containing the ordinary slope ζ(7) from the selection argument.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Examples

/-- The two-coordinate opening example, in ordinary and grid order. -/
def pair : Fin 2 → Coordinate := ![.inr (zetaReal 7),two]

/-- Prepend the ternary grid to the opening example. -/
def triple : Option (Fin 2) → Coordinate := extend three pair

/-- No independence input is needed for period membership. -/
theorem pair_mem : Periods pair := by
  intro i x he
  fin_cases i
  · have hx : zetaReal 7 = x := Sum.inr.inj he
    rw [← hx,← seven_value]
    exact old_mem _
  · cases he

/-- The two grids do not create new membership obligations. -/
theorem triple_mem : Periods triple := by
  rintro (_|i) x he
  · cases he
  exact pair_mem i x he

/-- The two initial slopes are a zeta value and a fourth power of
a different generator, up to a nonzero scalar. -/
theorem pair_initial (h : AlgebraicIndependent AlgNumbers Character.values) :
    InitialLI pair := by
  apply monomial_initial h ![zetaSeven,logTwo] _ ![1,128/225] _ ![1,4]
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;>
      norm_num [pair,alpha_ordinary,seven_value,logTwo_value,alpha_two]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [zetaSeven,logTwo]
  · intro i
    fin_cases i <;> norm_num

/-- The other two slopes lie in the algebra with log 3 removed. -/
theorem pair_except (i : Fin 2) :
    (alpha (pair i):ℂ) ∈ except Character.values logThree := by
  fin_cases i
  · change (zetaReal 7:ℂ) ∈ _
    rw [← seven_value]
    exact except_mem (by simp [zetaSeven,logThree])
  change (alpha two:ℂ) ∈ _
  rw [alpha_two,← logTwo_value]
  refine mul_mem ?_ (pow_mem (except_mem ?_) 4)
  · simpa using rat_mem (except Character.values logThree) (128/225)
  · intro he
    have h : (2:ℕ) = 3 := congrArg Subtype.val (Sum.inl.inj (Option.some.inj he))
    contradiction

/-- In an affine relation with nonzero ternary coefficient one could
recover log 3 algebraically using log 2 and the remaining generators. -/
theorem triple_initial (h : AlgebraicIndependent AlgNumbers Character.values) :
    InitialLI triple := by
  let A := except Character.values logThree
  apply (pair_initial h).extend
  intro a b he
  have hm : (alpha three:ℂ) ∈ A := by
    rw [he,Complex.ofReal_add,Complex.ofReal_ratCast,Complex.ofReal_sum]
    apply A.add_mem (rat_mem _ _)
    refine A.sum_mem fun i _ => ?_
    rw [Complex.ofReal_mul,Complex.ofReal_ratCast]
    exact A.mul_mem (rat_mem _ _) (pair_except i)
  have h₂ : (Real.log 2:ℂ) ∈ A := by
    rw [← logTwo_value]
    apply except_mem
    intro he'
    have h' : (2:ℕ) = 3 := congrArg Subtype.val (Sum.inl.inj (Option.some.inj he'))
    contradiction
  have hp : ((Real.log 3:ℂ) - Real.log 2)^4 ∈ A := by
    have hr : (65/72:ℂ) ∈ A := by simpa using rat_mem A (65/72)
    convert A.mul_mem hr hm using 1
    rw [alpha_three]
    ring
  have ha : IsAlgebraic A ((Real.log 3:ℂ) - Real.log 2) :=
    IsAlgebraic.of_pow (by decide : 0 < 4)
      (isAlgebraic_algebraMap (A := ℂ) (⟨_,hp⟩ : A))
  have hb : IsAlgebraic A (Real.log 2:ℂ) :=
    isAlgebraic_algebraMap (A := ℂ) (⟨_,h₂⟩ : A)
  apply except_trans h logThree
  rw [logThree_value]
  simpa only [sub_add_cancel] using ha.add hb

end Examples

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
