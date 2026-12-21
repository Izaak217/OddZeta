module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchExteriorExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Linear coordinates on the entire rational kernel of the wedge · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Alternating

open Finset
open scoped Classical

open Primitive Symbols
open scoped TensorProduct

open Character.Distribution

variable {V P I : Type} [AddCommGroup V] [Module ℂ V] [Fintype I]
    {D : Places V P} {x : I → ℂ}

/-- The kernel of the rational exterior map on all the auxiliary arguments. -/
def relations (D : Places V P) (x : I → ℂ) : Submodule ℚ (I → ℚ) :=
  LinearMap.ker (Fintype.linearCombination ℚ
    (fun i ↦ wedge (D.left (x i)) (D.v (x i))))

/-- The tensor identity for a kernel vector. -/
theorem relation_eq (w : relations D x) :
    ∑ i, w.val i • wedge (D.left (x i)) (D.v (x i)) = 0 := w.property

namespace Mixed

variable (S : Mixed D x)

/-- Baer subtraction on all kernel vectors at once. -/
def difference : relations D x →ₗ[ℚ] S.E :=
  (Fintype.linearCombination ℚ S.marking.difference).comp (relations D x).subtype

/-- The Baer difference has no projection modulo the unit. -/
theorem image_zero (w : relations D x) : S.image (S.difference w) = 0 := by
  change S.marking.image (∑ i, w.val i • S.marking.difference i) = 0
  rw [map_sum]
  simp only [_root_.map_smul,S.marking.image_difference]
  simp_rw [smul_comm _ ((2 : ℚ)⁻¹)]
  rw [← Finset.smul_sum,relation_eq w,smul_zero]

/-- The pure marked extension retained after Baer subtraction. -/
def purePart : relations D x →ₗ[ℚ] LinearMap.ker S.image :=
  S.difference.codRestrict _ S.image_zero

/-- The shear and the circular classes constitute a basis, deduced from
the regulator and the dimension bound. -/
def basis : Module.Basis (Option (Half S.old.m)) ℚ (LinearMap.ker S.image) :=
  Module.Basis.mk S.old.independent S.old.spans.ge

/-- Every coordinate depends rationally and linearly on the kernel vector. -/
def coefficient (a : Option (Half S.old.m)) : relations D x →ₗ[ℚ] ℚ :=
  (S.basis.coord a).comp S.purePart

/-- An arbitrary additive reading sees these same coefficients. This applies
to the upper comparison entries and to the arithmetic entries alike. -/
theorem read {K : Type} [AddCommGroup K] [Module ℚ K]
    (L : LinearMap.ker S.image →ₗ[ℚ] K) (w : relations D x) :
    L (S.purePart w) = S.coefficient none w • L S.old.shear +
      ∑ a, S.coefficient (some a) w • L (S.old.root a) := by
  have h : ∑ a, S.coefficient a w • S.basis a = S.purePart w :=
    S.basis.sum_repr _
  have hb (a) : S.basis a = S.old.vectors a := by
    rw [basis,Module.Basis.coe_mk]
  rw [← h,map_sum,Fintype.sum_option]
  simp only [_root_.map_smul,hb,Pure.vectors]

/-- The common correction accounting for the original Betti shear and
all the changes from the circular columns to their projected markings. -/
def shift : relations D x →ₗ[ℚ] ℚ :=
  S.coefficient none + ∑ a, (S.root_period a).choose • S.coefficient (some a)

/-- Removing the same rational offsets works for any additive reading with
a specified value on the shear. -/
theorem read_adjusted {K : Type} [AddCommGroup K] [Module ℚ K]
    (L : LinearMap.ker S.image →ₗ[ℚ] K) (w : relations D x)
    (y : K) (d : Half S.old.m → K) (hy : L S.old.shear = y)
    (hd : ∀ a, L (S.old.root a) = (S.root_period a).choose • y + d a) :
    L (S.purePart w) = S.shift w • y + ∑ a, S.coefficient (some a) w • d a := by
  rw [S.read,hy,shift,LinearMap.add_apply,LinearMap.sum_apply,add_smul,Finset.sum_smul]
  simp only [hd,smul_add,sum_add_distrib,LinearMap.smul_apply,smul_eq_mul,
    mul_smul,add_assoc]
  congr 2
  apply sum_congr rfl
  intro a _
  exact smul_comm _ _ _
end Mixed

end OddZeta.V3.Lerch.Alternating
end

#lint+ docBlameThm
