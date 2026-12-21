module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightBound
public import OddZeta.V3.GammaWeightProducts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The unconditional relative Gamma degree upper bound for every sublist · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


open OddZeta.V3.GammaWeight.Dist

variable {N : ℕ} {ι : Type} [Fintype ι]

/-- The real logarithm attached to an actual numerator. -/
def reading (a : Num N) : ℝ := centeredLog ((a.val : ℝ)/N)

/-- Real and complex conventions agree with the exact square and period. -/
theorem reading_exp (a : Num N) :
    Complex.exp (reading a : ℂ) = gamma a ^ 2 / (2*(Real.pi : ℂ)) := by
  have ha := pos a
  have hn := ha.trans (lt a)
  rw [reading,exp_centered (by positivity),Complex.ofReal_div,Complex.ofReal_natCast,
    Complex.ofReal_natCast,gamma]

/-- A square differs from the exponential by an old nonzero factor. -/
theorem reading_iff {F : Type} [Field F] [Algebra F ℂ] {p x : ℂ} {l : ℝ}
    (hp : IsAlgebraic F p) (hn : p ≠ 0) (he : Complex.exp (l : ℂ) = x ^ 2 / p) :
    l ∈ relativeLogs F ↔ IsAlgebraic F x := by
  change IsAlgebraic F (Complex.exp (l : ℂ)) ↔ _
  rw [he]
  constructor
  · intro h
    have ht := h.mul hp
    rw [div_mul_cancel₀ _ hn] at ht
    exact IsAlgebraic.of_pow (show 0 < 2 by decide) ht
  · intro h
    exact mem_algebraicClosure_iff.mp ((algebraicClosure F ℂ).div_mem
      (mem_algebraicClosure_iff.mpr (h.pow 2)) (mem_algebraicClosure_iff.mpr hp))

/-- The only required old constant is pi. Algebraic closure of the base
and membership of the imaginary unit in the base are both unnecessary. -/
theorem two_pi_mem {K : IntermediateField ℚ ℂ} (hπ : (Real.pi : ℂ) ∈ K)
    (F : IntermediateField K ℂ) : 2*(Real.pi : ℂ) ∈ F :=
  F.mul_mem (by norm_num) (F.algebraMap_mem (⟨Real.pi,hπ⟩ : K))

/-- Exact symbolic upper bound for an arbitrary finite table of Gamma
arguments on a common level. No period conjecture enters this direction. -/
theorem trdeg_le [NeZero N] (K : IntermediateField ℚ ℂ) (hπ : (Real.pi : ℂ) ∈ K)
    (a : ι → Num N) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range (gamma ∘ a))) ≤
      (Module.finrank ℚ (Submodule.span ℚ (Set.range (weight ∘ a))) : Cardinal) := by
  refine rank_bound K (weight ∘ a) (gamma ∘ a) (reading ∘ a) (log_relation a) ?_
  intro F i
  have hp : IsAlgebraic F (2*(Real.pi : ℂ)) :=
    isAlgebraic_algebraMap (A := ℂ) (⟨_,two_pi_mem hπ F⟩ : F)
  exact reading_iff hp (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    (reading_exp (a i))


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
