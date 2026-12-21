module

import Batteries.Tactic.Lint
public import OddZeta.V3.WindowBasis
public import OddZeta.V3.WindowEuler
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Algebraic and polynomial coefficients of a complete sample · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.EulerWindow

open Polynomial Finset WindowField

variable {K I J : Type} [Field K] {s : ℕ}

/-- The circular indices lie in two residue classes with s moments each. -/
abbrev Slots (s : ℕ) := Fin 2 × Fin s

/-- Polynomial channel of one row, with the direct harmonic term
already absorbed into the second residue at moment zero. -/
def poly (L : Slots s → K) : K[X] :=
  ∑ i : Fin s, C (L (peak (s-i.val), i) * (factor (s-i.val) : K)) * X^(s-i.val)

/-- Ordinary channels of this row. -/
def affine (L : Slots s → K) (R : I → K) : Fin s ⊕ I → K :=
  Sum.elim (fun i => L (side (s-i.val), i)) R

/-- Ordinary observations in the scaling of the circular vector. -/
def numbers (s : ℕ) (y : I → ℂ) : Fin s ⊕ I → ℂ :=
  Sum.elim (fun i => circleLimit s (side (s-i.val), i)) y

/-- Every term has positive degree. -/
theorem coeff_zero_poly (L : Slots s → K) : (poly L).coeff 0 = 0 := by
  rw [poly, finsetSum_coeff]
  apply sum_eq_zero
  intro i _
  rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by have := i.isLt; omega), mul_zero]

/-- Each degree comes from exactly one critical slot. -/
theorem coeff_poly (L : Slots s → K) (i : Fin s) :
    (poly L).coeff (s-i.val) = L (peak (s-i.val), i) * (factor (s-i.val) : K) := by
  rw [poly, finsetSum_coeff, sum_eq_single i]
  · rw [coeff_C_mul, coeff_X_pow, ite_eq_left rfl, mul_one]
  · intro j _ h
    have hj : j.val ≠ i.val := fun he => h (Fin.ext he)
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by have := i.isLt; have := j.isLt; omega), mul_zero]
  · simp

variable [Algebra K ℂ]

/-- Evaluation of a coefficient vector after complex scalar extension. -/
def pair {T : Type} [Fintype T] (L : T → K) (v : T → ℂ) :=
  ∑ i, algebraMap K ℂ (L i) * v i

/-- Exact translation to the polynomial observation model. -/
theorem observe_eq [Fintype I] (L : J → Slots s → K) (R : J → I → K) (y : I → ℂ) (j : J) :
    observe (fun k => affine (L k) (R k)) (fun k => poly (L k))
      (Real.pi : ℂ) (numbers s y) j = pair (L j) (circleLimit s) + pair (R j) y := by
  simp only [observe, poly, map_sum, map_mul, aeval_C, aeval_X, map_pow,
    map_ratCast, affine, numbers, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    pair, ← add_assoc]
  congr 1
  rw [← sum_add_distrib, Fintype.sum_prod_type_right]
  apply sum_congr rfl
  intro i _
  rw [split_pair (s-i.val), peak_eq, mul_assoc]

/-- Substituting a weighted sum of sample rows against an arbitrary column. -/
theorem pair_sum {T : Type} [Fintype T] [Fintype J] (w : J → K) (L : J → T → K)
    (v : T → ℂ) :
    ∑ j, algebraMap K ℂ (w j) * pair (L j) v =
      pair (fun i => ∑ j, w j * L j i) v := by
  simp only [pair, Finset.mul_sum, map_sum, map_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

omit [Algebra K ℂ] in
/-- Coefficients of the single-parameter channel recover the entire critical
column of a linear combination extracting pi. -/
theorem critical_sum [CharZero K] [Fintype J] (L : J → Slots s → K) (w : J → K)
    (he : ∑ j, C (w j) * poly (L j) = X) (i : Fin s) :
    ∑ j, w j * L j (peak (s-i.val), i) = if s-i.val = 1 then 4 else 0 := by
  have h := congrArg (fun p : K[X] => p.coeff (s-i.val)) he
  simp only [finsetSum_coeff, coeff_C_mul, coeff_poly, ← mul_assoc, ← Finset.sum_mul,
    coeff_X] at h
  have hh : (factor (s-i.val) : K) ≠ 0 := by
    exact_mod_cast factor_ne_zero (Nat.sub_pos_of_lt i.isLt)
  apply mul_right_cancel₀ hh
  rw [h]
  by_cases hi : s-i.val = 1
  · norm_num [hi, factor_one]
  · simp [hi, Ne.symm hi]

end OddZeta.V3.Quotient.EulerWindow

#lint+ docBlameThm
