module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticRational
public import OddZeta.V3.GeneralMotionSymplecticEntries
import Mathlib.Tactic.Ring

/-! # Rational compact markings from two symplectic bases · v3.0.0

The only comparison needed for the marked spaces is equality of
the two Gram matrices up to one invertible Tate scale. The vector
and operator comparisons are explicitly constructed.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Sp slide Perfect)
open GeneralMotion (Regular PolynomialMap)

variable {K V V₀ : Type} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [AddCommGroup V₀] [Module ℚ V₀]
    {P₀ : Form ℚ V₀} {P : Form K V}

variable {I : Type} [Fintype I] (b₀ : Basis I ℚ V₀) (b : Basis I K V)

namespace RationalMark

/-- The individual matrix entries in a given basis. -/
def entry (i : I × I) : End K V →ₗ[K] K where
  toFun m := b.coord i.1 (m (b i.2))
  map_add' m n := by rw [LinearMap.add_apply,map_add]
  map_smul' a m := by rw [LinearMap.smul_apply,map_smul,RingHom.id_apply]

omit [CharZero K] [Fintype I] in
/-- These entries separate all matrices. -/
theorem separates (m : End K V) (h : ∀ i, entry b i m = 0) : m = 0 := by
  apply b.ext
  intro j
  rw [LinearMap.zero_apply,← b.forall_coord_eq_zero_iff]
  exact fun i => h (i,j)

/-- Extension on column vectors through the two chosen bases. -/
def vector : V₀ →+ V where
  toFun x := ∑ i, ((b₀.repr x i : ℚ) : K) • b i
  map_zero' := by simp
  map_add' x y := by
    simp only [map_add,Finsupp.add_apply,Rat.cast_add,add_smul,Finset.sum_add_distrib]

/-- Rational linearity in coordinates. -/
theorem vector_scale (a : ℚ) (x : V₀) :
    vector b₀ b (a • x) = (a : K) • vector b₀ b x := by
  simp only [vector,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_smul,Finsupp.smul_apply,
    smul_eq_mul,Rat.cast_mul,Finset.smul_sum,mul_smul]

/-- Every basis vector matches the corresponding basis vector over K. -/
theorem vector_basis (i : I) : vector b₀ b (b₀ i) = b i := by
  classical
  simp [vector,Finsupp.single_apply,apply_ite]

/-- The scalar-extended basis spans the extended vector space. -/
theorem vector_span : Submodule.span K (Set.range (vector b₀ b)) = ⊤ := by
  apply top_unique
  rw [← b.span_eq]
  exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨b₀ i,vector_basis b₀ b i⟩)

/-- The marked operator is obtained by acting on all basis columns. -/
def operator (m : End ℚ V₀) : End K V := b.constr K (fun i => vector b₀ b (m (b₀ i)))

/-- The operator marking agrees with the vector marking on every column. -/
theorem operator_apply (m : End ℚ V₀) (x : V₀) :
    operator b₀ b m (vector b₀ b x) = vector b₀ b (m x) := by
  have h : vector b₀ b x = ∑ i, ((b₀.repr x i : ℚ) : K) • b i := rfl
  rw [h]
  conv_rhs => rw [← b₀.sum_repr x]
  simp only [operator,map_sum,map_smul,b.constr_basis,vector_scale]

/-- Coordinates of a vector extend by the field inclusion. -/
theorem coordinate (x : V₀) (i : I) :
    b.coord i (vector b₀ b x) = (b₀.coord i x : K) := by
  classical
  have h : vector b₀ b x = ∑ i, ((b₀.repr x i : ℚ) : K) • b i := rfl
  rw [h]
  simp [Basis.coord_apply,Finsupp.single_apply]

/-- The matched matrix entries of rational operators. -/
theorem operator_entry (m : End ℚ V₀) (i : I × I) :
    entry b i (operator b₀ b m) = (entry b₀ i m : K) := by
  change b.coord i.1 (operator b₀ b m (b i.2)) = _
  rw [operator,b.constr_basis,coordinate]
  rfl

/-- Compact marking from equality of the two pairing matrices up to
the fixed, common change of Tate basis. -/
def ofBasis (a : K) (ha : a ≠ 0)
    (gram : ∀ i j, P.ψ (b i) (b j) = a * (P₀.ψ (b₀ i) (b₀ j) : K)) :
    RationalMark P₀ P where
  vec := vector b₀ b
  scale := vector_scale b₀ b
  spans := vector_span b₀ b
  op := operator b₀ b
  apply := operator_apply b₀ b
  factor := a
  nonzero := ha
  pairing x y := by
    change P.ψ (∑ i, ((b₀.repr x i : ℚ) : K) • b i)
      (∑ j, ((b₀.repr y j : ℚ) : K) • b j) = _
    conv_rhs => rw [← b₀.sum_repr x,← b₀.sum_repr y]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
      smul_eq_mul,Rat.cast_sum,Rat.cast_mul,gram,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

end RationalMark
end OddZeta.V3.Symplectic

#lint+ docBlameThm
