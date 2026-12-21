module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Dependent third-kind values · v3.0.2

Rational linear combinations in the kernel of a finite family of rows.
The residual field requires no choice of basis among the logarithms.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Forms Forms.Abel Beta
open scoped Classical

namespace Kernel

variable {U V X : Type} [Fintype U] [AddCommGroup X] [Module ℚ X]

/-- A rational combination of a family, valued in any rational vector space. -/
def evaluate (x : U → X) : (U → ℚ) →ₗ[ℚ] X where
  toFun a := ∑ u, a u • x u
  map_add' a b := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c a := by simp only [Pi.smul_apply,smul_eq_mul,smul_smul,RingHom.id_apply,Finset.smul_sum]

/-- Kernel of the symmetric tensor projection, as a type of relations. -/
abbrev Relations (M : U → V → ℚ) := ↥(LinearMap.ker (evaluate M))

/-- Residual logarithmic readings on every rational relation. -/
def remainder (M : U → V → ℚ) (r : U → ℂ) (a : Relations M) : ℂ :=
  evaluate r a.val

/-- Formula for the evaluation of complex values. -/
theorem eval_eq (y : U → ℂ) (a : U → ℚ) :
    evaluate y a = ∑ u, (a u:ℂ) * y u := by
  change ∑ u, a u • y u = _
  simp only [Rat.smul_def]

/-- Any rational combination of values in a field lies in that field. -/
theorem eval_mem {K : Type} [Field K] [Algebra K ℂ] {L : IntermediateField K ℂ}
    {x : U → ℂ} (h : ∀ u, x u ∈ L) (a : U → ℚ) : evaluate x a ∈ L := by
  rw [eval_eq]
  exact L.sum_mem fun u _ => L.mul_mem (SubfieldClass.ratCast_mem _ _) (h u)

/-- The residual coefficient vector after subtracting a combination. -/
def residual {A : Type} [Fintype A] (t : A → U) (u : U) (c : A → ℚ) : U → ℚ :=
  Pi.single u 1 - ∑ k, Pi.single (t k) (c k)

/-- Evaluation of a residual vector. -/
theorem residual_eq {A : Type} [Fintype A] (t : A → U) (u : U) (c : A → ℚ)
    (x : U → X) : evaluate x (residual t u c) = x u - ∑ k, c k • x (t k) := by
  have hs (v : U) (a : ℚ) : evaluate x (Pi.single v a) = a • x v := by
    change ∑ j, (Pi.single v a : U → ℚ) j • x j = _
    simp [Pi.single_apply,ite_smul]
  rw [residual,map_sub,map_sum]
  simp only [hs,one_smul]

variable [Fintype V] {B : IntermediateField ℚ ℂ} {M : U → V → ℚ}
    {y r : U → ℂ} {z : V → ℂ}

/-- A linear reading plus an arbitrary complex correction and a ground constant. -/
def Model (B : IntermediateField ℚ ℂ) (M : U → V → ℚ) (y r : U → ℂ) (z : V → ℂ) : Prop :=
  ∀ u, y u - (∑ v, (M u v:ℂ) * z v) - r u ∈ B

/-- A relation removes the entire linear reading, leaving its correction
up to an element of the ground field. -/
theorem Model.cancel (h : Model B M y r z) (a : Relations M) :
    evaluate y a.val - remainder M r a ∈ B := by
  have hz : ∑ u, a.val u • M u = 0 := a.property
  have hv (v : V) : ∑ u, (a.val u:ℂ) * (M u v:ℂ) = 0 := by
    have hf := congrFun hz v
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hf
    exact_mod_cast hf
  have he : (∑ u, (a.val u:ℂ) * ∑ v, (M u v:ℂ) * z v) = 0 := by
    simp only [Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul,hv,zero_mul,Finset.sum_const_zero]
  have hm := B.sum_mem (t := Finset.univ) fun u _ =>
    B.mul_mem (SubfieldClass.ratCast_mem B (a.val u)) (h u)
  simp only [mul_sub,Finset.sum_sub_distrib,he,sub_zero] at hm
  rw [remainder,eval_eq,eval_eq]
  exact hm

end Kernel

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
