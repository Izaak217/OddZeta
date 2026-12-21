module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerBasic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerOddPrimitive · v3.0.0

The log ratio for the odd rotations in even degree.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Euler

open Real Set MeasureTheory Filter Topology

variable {q : ℕ} {s t x y : ℝ} {ε z w : ℂ}


/-- Translation of the tangent half-angle parameter appearing in (5). -/
def A (z v : ℝ) : ℝ := 1 + z*v/(1+Y 2 v)

/-- Both numerator and denominator are strictly positive. -/
theorem A_pos (ht : t ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ico (0:ℝ) 1) :
    0 < A t x - Y 2 t ∧ 0 < A t x + Y 2 t := by
  have hy := Y_pos (by decide : 0 < 2) hx
  have ht' := Y_pos (by decide : 0 < 2) (show t ∈ Ico (0:ℝ) 1 from ⟨ht.1.le,ht.2⟩)
  have hb := Y_sq (by decide : 0 < 2) (show t ∈ Ico (0:ℝ) 1 from ⟨ht.1.le,ht.2⟩)
  have ha : 1 ≤ A t x := le_add_of_nonneg_right
    (div_nonneg (mul_nonneg ht.1.le hx.1) (by positivity))
  constructor
  · nlinarith [sq_pos_of_pos ht.1]
  linarith

/-- Exact rate of the translated parameter. -/
theorem A_deriv (t : ℝ) (hx : x ∈ Ico (0:ℝ) 1) :
    HasDerivAt (A t) (t/((1+Y 2 x)*Y 2 x)) x := by
  have hy := Y_pos (by decide : 0 < 2) hx
  have hn : 1+Y 2 x ≠ 0 := by positivity
  have he := Y_sq (by decide : 0 < 2) hx
  have h := (((hasDerivAt_id' x).const_mul t).div
    ((Y_deriv (by decide : 0 < 2) hx).const_add 1) hn).const_add 1
  convert h using 1 <;> try rfl
  rw [rate]
  norm_num
  field_simp
  nlinarith [congrArg (fun u => t*u) he]

/-- Product of the two factors in the logarithmic derivative. -/
theorem A_identity (ht : t ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ico (0:ℝ) 1) :
    (A t x-Y 2 t)*(A t x+Y 2 t) = 2*t*(x+t)/(1+Y 2 x) := by
  have hy := Y_pos (by decide : 0 < 2) hx
  have hn : 1+Y 2 x ≠ 0 := by positivity
  have he := Y_sq (by decide : 0 < 2) hx
  have ht' := Y_sq (by decide : 0 < 2) (show t ∈ Ico (0:ℝ) 1 from ⟨ht.1.le,ht.2⟩)
  rw [mul_comm,← sq_sub_sq,ht',A]
  field_simp
  linear_combination t^2*he

/-- The real primitive of the sum of odd residues in the variable v. -/
def oddPrimitive (t x : ℝ) : ℝ :=
  Real.log (A t x-Y 2 t) - Real.log (A t x+Y 2 t)

/-- Differentiation is regular even at the initial endpoint. -/
theorem primitive_deriv (ht : t ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ico (0:ℝ) 1) :
    HasDerivAt (oddPrimitive t) (Y 2 t/((x+t)*Y 2 x)) x := by
  have hy := Y_pos (by decide : 0 < 2) hx
  have hn : 1+Y 2 x ≠ 0 := by positivity
  have hq := add_pos_of_nonneg_of_pos hx.1 ht.1
  have hf := ht.1
  obtain ⟨ha,hb⟩ := A_pos ht hx
  have hd := A_deriv t hx
  have h := ((hd.sub_const (Y 2 t)).log ha.ne').sub ((hd.add_const (Y 2 t)).log hb.ne')
  convert h using 1 <;> try rfl
  calc
    Y 2 t/((x+t)*Y 2 x) = (2*Y 2 t*(t/((1+Y 2 x)*Y 2 x)))/((A t x-Y 2 t)*(A t x+Y 2 t)) := by
      rw [A_identity ht hx]
      field_simp
    _ = _ := by field_simp; ring


end OddZeta.V3.Beta.Euler

#lint+ docBlameThm
