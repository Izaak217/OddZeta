module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientCubicMatrix
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientCubicSystem · v3.0.0

The actual forward filter contributes its finite sum of monomial
columns, and a short selector forces the resulting determinant to vanish.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction.Cubic

open Polynomial Finset

open Filter

open Minor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D : Source ℂ} {b : ℂ} {χ : Bool → ℂ} {N h : ℕ}

/-- Matrix from all taps of the filter. -/
def full (D : Data) (χ : Bool → ℂ) (b : ℂ) (x : ι → ℚ) (r : ι → ℕ) (N h : ℕ) :
    Matrix (Fin 5) (Fin 5) ℂ :=
  combine (damping x) (fun S =>
    tap D χ b ((-1)^S.card) (∑ i ∈ S, r i) N h) h

/-- One of the first four columns is precisely the projection of a
monomial multiplied by the filter and translated to the chosen origin. -/
theorem column_eq (hc : χ false ≠ 0) (hχ : ∀ t, point D.a t ^ N = χ t)
    (hb : ∀ t, point D.a t ^ h = point b t) (x : ι → ℚ) (r : ι → ℕ)
    (i : Fin 5) (j : Fin 4) :
    full (coordinates D χ hc) χ b x r N h i j.castSucc =
      project D χ (X^N * (product r (fun t => (x t : ℂ)^h) * X^j.val).comp (X^h)) i := by
  rw [expansion, sum_mul, Polynomial.sum_comp, mul_sum, map_sum, Finset.sum_apply]
  apply sum_congr rfl
  intro S _
  rw [mul_assoc,← pow_add,mul_comp,C_comp,X_pow_comp,← pow_mul,mul_left_comm,← pow_add,
    C_mul',map_smul,Pi.smul_apply,smul_eq_mul,project_power hc hχ hb,
    Pi.smul_apply,smul_eq_mul]
  simp only [tap,weight,system,Matrix.of_apply,Fin.val_castSucc,j.isLt,ite_true]
  ring

omit [DecidableEq ι] in
/-- The last column is a scalar multiple of the target. -/
theorem last_eq (D : Data) (χ : Bool → ℂ) (b : ℂ) (x : ι → ℚ) (r : ι → ℕ)
    (N h : ℕ) (i : Fin 5) :
    full D χ b x r N h i (Fin.last 4) =
      (∑ S : Finset ι, (damping x S : ℂ)^h * (-1)^S.card) * target D i := by
  rw [sum_mul]
  apply sum_congr rfl
  intro S _
  simp only [tap,weight,system,Matrix.of_apply,Fin.val_last,lt_self_iff_false,
    ite_false,target,one_pow,one_mul,mul_assoc]

/-- The projected equations use only powers zero through three. -/
theorem projected (hc : χ false ≠ 0) (hχ : ∀ t, point D.a t ^ N = χ t)
    (hb : ∀ t, point D.a t ^ h = point b t) (x : ι → ℚ) (r : ι → ℕ)
    {Q : ℂ[X]} (hq : Q.natDegree ≤ 3) (i : Fin 5) :
    project D χ (X^N * (product r (fun t => (x t : ℂ)^h) * Q).comp (X^h)) i =
      ∑ j : Fin 4, Q.coeff j.val * full (coordinates D χ hc) χ b x r N h i j.castSucc := by
  have he : Q = ∑ j : Fin 4, C (Q.coeff j.val) * X^j.val := by
    rw [Fin.sum_univ_eq_sum_range (fun j => C (Q.coeff j) * X^j)]
    exact Q.as_sum_range_C_mul_X_pow' (by omega)
  conv_lhs => rw [he]
  rw [mul_sum,Polynomial.sum_comp,mul_sum,map_sum,Finset.sum_apply]
  apply sum_congr rfl
  intro j _
  rw [column_eq hc hχ hb, mul_left_comm _ (C _), mul_comp,C_comp,
    mul_left_comm _ (C _), C_mul',map_smul,Pi.smul_apply,smul_eq_mul]

/-- A selecting polynomial implies a nontrivial column relation. -/
theorem singular (hc : χ false ≠ 0) (hχ : ∀ t, point D.a t ^ N = χ t)
    (hb : ∀ t, point D.a t ^ h = point b t) (x : ι → ℚ) (r : ι → ℕ)
    (he : Selects D 3 N h (product r (fun t => (x t : ℂ)^h))) :
    (full (coordinates D χ hc) χ b x r N h).det = 0 := by
  obtain ⟨Q,hq,c,hd⟩ := he
  let a : ℂ := ∑ S : Finset ι, (damping x S : ℂ)^h * (-1)^S.card
  let v : Fin 5 → ℂ := fun j => if j.val < 4 then a * Q.coeff j.val else -1
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨v,?_,?_⟩
  · intro hv
    have hz := congrFun hv (Fin.last 4)
    simp [v] at hz
  funext i
  have ht := project_eq D χ hc hd
  change project D χ (X^N * (product r (fun t => (x t : ℂ)^h) * Q).comp (X^h)) =
    target (coordinates D χ hc) at ht
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_castSucc,last_eq]
  have hv (j : Fin 4) : v j.castSucc = a * Q.coeff j.val := ite_eq_left j.isLt
  have hl : v (Fin.last 4) = -1 := ite_eq_right (by decide)
  rw [hl,← congrFun ht i,projected hc hχ hb x r hq,mul_sum]
  simp only [hv,a,mul_neg_one,Pi.zero_apply,← sub_eq_add_neg,sub_eq_zero]
  apply sum_congr rfl
  intro j _
  ring


end OddZeta.V3.Quotient.Obstruction.Cubic

#lint+ docBlameThm
