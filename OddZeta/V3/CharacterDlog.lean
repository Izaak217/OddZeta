module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterPower
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Logarithmic differential and normal-first orientation · v3.0.0

An ordered top exterior product of one-forms is represented by the
determinant of its rows in the ordered differential basis. Moving the
last row to the front contributes the sign of a cycle. The extra minus
comes from taking the reciprocal of the normal coordinate.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube.Pair

open Finset

variable {K : Type} [Field K] {d n : ℕ} {z : K}

/-- Ordered logarithmic differentials of the first d coordinates,
with an arbitrary one-form in the last row. -/
def ordered (t v : Fin (d+1) → K) : Matrix (Fin (d+1)) (Fin (d+1)) K :=
  Matrix.of fun i j => if i = Fin.last d then v j else if i = j then (t i)⁻¹ else 0

/-- The coefficient of the ordered wedge. -/
theorem ordered_det (t v : Fin (d+1) → K) :
    (ordered t v).det = (∏ i, Fin.init t i)⁻¹ * v (Fin.last d) := by
  have h : (ordered t v).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have he := (hij.trans_le (Fin.le_last j)).ne
    simp only [ordered, Matrix.of_apply, ite_eq_right he, ite_eq_right hij.ne]
  rw [Matrix.det_of_isLowerTriangular _ h, Fin.prod_univ_castSucc]
  simp only [ordered, Matrix.of_apply, Fin.castSucc_ne_last, ite_false, ite_true,
    prod_inv_distrib, Fin.init]

/-- Logarithmic differential of the normal equation. -/
def dlog (z : K) (t : Fin n → K) (i : Fin n) : K := slope z t i / normal z t

/-- Rational coefficient of the polylogarithm form. -/
def integrand (z : K) (t : Fin n → K) : K := z / normal z t

/-- With dlog f last the determinant is minus the desired fraction. -/
theorem normal_last (z : K) (t : Fin (d+1) → K) (ht : ∏ i, t i ≠ 0) :
    (ordered t (dlog z t)).det = -integrand z t := by
  rw [ordered_det, dlog, slope_last, integrand, neg_div, mul_neg, ← mul_div_assoc,
    mul_left_comm, inv_mul_cancel₀ (init_ne ht), mul_one]

/-- Formula (5) in the ordered top differential basis, with the
reciprocal normal coordinate in the last position. -/
theorem logarithmic_wedge (z : K) (t : Fin (d+1) → K) (ht : ∏ i, t i ≠ 0) :
    (ordered t (-dlog z t)).det = integrand z t := by
  rw [ordered_det, Pi.neg_apply, mul_neg, ← ordered_det, normal_last z t ht, neg_neg]

/-- Moving the last row to the first position by the inverse cycle. -/
def normalFirst (z : K) (t : Fin (d+1) → K) : Matrix (Fin (d+1)) (Fin (d+1)) K :=
  (ordered t (dlog z t)).submatrix (finRotate (d+1)).symm id

/-- The first row after rotation is exactly dlog f. -/
theorem normalFirst_zero (z : K) (t : Fin (d+1) → K) (i : Fin (d+1)) :
    normalFirst z t 0 i = dlog z t i := by
  have he : (finRotate (d+1)).symm 0 = Fin.last d :=
    (Equiv.symm_apply_eq _).mpr finRotate_last.symm
  simp only [normalFirst, Matrix.submatrix_apply, he, ordered, Matrix.of_apply, ite_true, id_eq]

/-- The remaining rows are the original coordinate logarithms in order. -/
theorem normalFirst_succ (z : K) (t : Fin (d+1) → K) (i : Fin d) (j : Fin (d+1)) :
    normalFirst z t i.succ j = if i.castSucc = j then (t i.castSucc)⁻¹ else 0 := by
  have he : (finRotate (d+1)).symm i.succ = i.castSucc :=
    (Equiv.symm_apply_eq _).mpr (finRotate_of_lt i.isLt).symm
  simp only [normalFirst, Matrix.submatrix_apply, he, ordered, Matrix.of_apply,
    Fin.castSucc_ne_last, ite_false, id_eq]

/-- The normal-first determinant has sign (-1)^(d+1), with the extra
minus independent of the sign of the row permutation. -/
theorem normal_first (z : K) (t : Fin (d+1) → K) (ht : ∏ i, t i ≠ 0) :
    (normalFirst z t).det = (-1 : K) ^ (d+1) * integrand z t := by
  rw [normalFirst, Matrix.det_permute, Equiv.Perm.sign_symm, sign_finRotate,
    Nat.add_sub_cancel, normal_last z t ht, pow_succ (-1 : K)]
  push_cast
  ring

/-- The orientation correction is its own inverse. -/
theorem corrected (z : K) (t : Fin (d+1) → K) (ht : ∏ i, t i ≠ 0) :
    (-1 : K) ^ (d+1) * (normalFirst z t).det = integrand z t := by
  rw [normal_first z t ht, ← mul_assoc, ← pow_two, ← pow_mul, mul_comm (d+1),
    pow_mul, neg_one_sq, one_pow, one_mul]

section Analytic

variable {L : Type} [NontriviallyNormedField L]

/-- The algebraic slope is the analytic derivative in this coordinate. -/
theorem deriv_normal (z : L) (t : Fin n → L) (i : Fin n) :
    HasDerivAt (fun x => normal z (Function.update t i x)) (slope z t i) (t i) := by
  simp_rw [coordinate]
  simpa only [mul_one] using
    (((hasDerivAt_id' (t i)).const_mul (slope z t i)).const_add 1)

/-- The coefficient in the reciprocal logarithmic differential is the
negative of the coefficient in dlog f, with no branch of log involved. -/
theorem deriv_reciprocal (z : L) (t : Fin n → L) (i : Fin n) (ht : normal z t ≠ 0) :
    deriv (fun x => (normal z (Function.update t i x))⁻¹) (t i) /
      (normal z t)⁻¹ = -dlog z t i := by
  have h := (deriv_normal z t i).inv (by rw [Function.update_eq_self]; exact ht)
  have hd := h.deriv
  simp only [Pi.inv_def, Function.update_eq_self] at hd
  rw [hd, dlog]
  field_simp

end Analytic

end OddZeta.V3.Character.Cube.Pair

#lint+ docBlameThm
