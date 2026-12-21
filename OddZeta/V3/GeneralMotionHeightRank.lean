module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionHeightGram
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-! # Nonsingularity of the rational leading matrix · v3.0.0

If the leading matrix were singular, clear denominators in a
rational null vector. Evaluating the height of this one integral
combination gives a strictly positive slope and a zero slope.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

namespace Height

open Filter
open scoped Topology

variable {I T U : Type} [Fintype I] [deI : DecidableEq I] [AddCommGroup U] [Module ℚ U]

namespace Estimate

variable (E : Estimate I T U) {u : ℕ → T}

omit deI in
/-- Matrix multiplication gives the pairings against any rational linear combination. -/
theorem mul_vector (t : T) (z : I → ℚ) (i : I) :
    (E.gram t).mulVec (fun j => (z j : ℝ)) i =
      E.B (E.p t i) (∑ j, z j • E.p t j) / E.h t := by
  rw [Matrix.mulVec,dotProduct,map_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,Rat.smul_def,gram,Matrix.of_apply]
  ring

omit deI in
/-- The integral quadratic expression is exactly a canonical height. -/
theorem energy (t : T) (z : I → ℤ) :
    ∑ i, (z i : ℝ) * (E.gram t).mulVec (fun j => ((z j : ℚ) : ℝ)) i =
      E.B (combine (E.p t) z) (combine (E.p t) z) / E.h t := by
  simp only [E.mul_vector t (fun j => (z j : ℚ)),Int.cast_smul_eq_zsmul]
  unfold combine
  rw [map_sum E.B,LinearMap.sum_apply,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul,LinearMap.smul_apply,zsmul_eq_mul,mul_div_assoc]

/-- Each matrix-vector product has the expected limiting coefficient. -/
theorem vector_limit (hh : Tendsto (fun n => E.h (u n)) atTop atTop)
    (v : I → ℚ) (i : I) :
    Tendsto (fun n => (E.gram (u n)).mulVec (fun j => (v j : ℝ)) i)
      atTop (𝓝 ((E.limit.mulVec v i : ℚ) : ℝ)) := by
  simp only [Matrix.mulVec,dotProduct,Rat.cast_sum,Rat.cast_mul]
  exact tendsto_finsetSum _ fun j _ => (E.gram_limit hh i j).mul_const _

/-- The leading rational determinant is nonzero as soon as some
sequence of arguments has height tending to infinity. -/
theorem limit_nonsingular (hh : Tendsto (fun n => E.h (u n)) atTop atTop) :
    E.limit.det ≠ 0 := by
  apply det_ne
  intro z hz he
  have ht (i : I) := (E.vector_limit hh (fun j => (z j : ℚ)) i).const_mul (z i : ℝ)
  have hsum := tendsto_finsetSum (Finset.univ : Finset I) (fun i _ => ht i)
  simp only [he,Pi.zero_apply,Rat.cast_zero,mul_zero,Finset.sum_const_zero,E.energy] at hsum
  have hzero : (E.d z : ℝ) = 0 := tendsto_nhds_unique (E.combination_limit hh z) hsum
  exact (E.positive z hz).ne' (Rat.cast_eq_zero.mp hzero)

end Estimate

end Height
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
