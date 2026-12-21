module

import Batteries.Tactic.Lint
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Ring

/-! # Saturated intersections in the geometric presentation · v3.0.0

The lattice used to present a rational subobject is its intersection
with the original lattice. Both the intersection and its quotient are
free. No comparison with a motivic reduction modulo two is used here.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube.Suspension.Lattice

variable {V : Type} [AddCommGroup V] [Module ℚ V]
  (L : Submodule ℤ V) (X : Submodule ℚ V)

/-- Intersection considered as a subgroup of the original lattice. -/
def cut : Submodule ℤ L := (X.restrictScalars ℤ).comap L.subtype

/-- No nonzero integer can carry an outside lattice vector into this intersection. -/
theorem saturated {a : ℤ} (ha : a ≠ 0) (x : L) (h : a • x ∈ cut L X) : x ∈ cut L X := by
  change a • x.val ∈ X at h
  change x.val ∈ X
  rw [← Int.cast_smul_eq_zsmul ℚ] at h
  simpa only [inv_smul_smul₀ (Int.cast_ne_zero.mpr ha : (a : ℚ) ≠ 0)] using
    X.smul_mem (a : ℚ)⁻¹ h

/-- The quotient by the intersection has no integer torsion. -/
theorem torsionFree : Module.IsTorsionFree ℤ (L ⧸ cut L X) := by
  apply Module.isTorsionFree_iff_smul_eq_zero.mpr
  intro a v
  obtain ⟨x, rfl⟩ := (cut L X).mkQ_surjective v
  rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
  intro h
  exact or_iff_not_imp_left.mpr fun ha => saturated L X ha x h

/-- The subobject and the quotient are finite free over the integers. -/
theorem free [Module.Finite ℤ L] :
    Module.Finite ℤ (cut L X) ∧ Module.Free ℤ (cut L X) ∧
    Module.Finite ℤ (L ⧸ cut L X) ∧ Module.Free ℤ (L ⧸ cut L X) := by
  have := torsionFree L X
  have : IsNoetherian ℤ L := isNoetherian_of_isNoetherianRing_of_finite _ _
  have : Module.Finite ℤ (cut L X) := inferInstance
  have : Module.IsTorsionFree ℤ (cut L X) := by
    apply Module.isTorsionFree_iff_smul_eq_zero.mpr
    intro a v hv
    have he : (a : ℚ) • v.val.val = 0 := by
      rw [Int.cast_smul_eq_zsmul]
      exact congrArg (fun u : cut L X => u.val.val) hv
    by_cases h : a = 0
    · exact Or.inl h
    apply Or.inr
    apply Subtype.ext
    apply Subtype.ext
    have ht := congrArg (fun y : V => (a : ℚ)⁻¹ • y) he
    change v.val.val = 0
    simpa only [inv_smul_smul₀ (Int.cast_ne_zero.mpr h : (a : ℚ) ≠ 0), smul_zero] using ht
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩

/-- A vector in the rational span of a lattice has an integral nonzero multiple. -/
theorem denominator {x : V} (hx : x ∈ Submodule.span ℚ (L : Set V)) :
    ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ L := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by rw [one_smul]; exact hx⟩
  | zero => exact ⟨1, one_ne_zero, by rw [smul_zero]; exact L.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,ha,hx⟩ := hx
    obtain ⟨b,hb,hy⟩ := hy
    refine ⟨a*b,mul_ne_zero ha hb,?_⟩
    rw [smul_add, mul_comm a b, mul_smul, mul_comm b a, mul_smul]
    exact L.add_mem (L.smul_mem _ hx) (L.smul_mem _ hy)
  | smul q x _ hx =>
    obtain ⟨a,ha,hx⟩ := hx
    refine ⟨a*q.den,mul_ne_zero ha (Int.natCast_ne_zero.mpr q.den_ne_zero),?_⟩
    have he : (a * (q.den : ℤ)) • (q • x) = q.num • (a • x) := by
      rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ q.num,
        ← Int.cast_smul_eq_zsmul ℚ a, Int.cast_mul, Int.cast_natCast,
        smul_smul, smul_smul, mul_assoc, Rat.den_mul_eq_num, mul_comm]
    rw [he]
    exact L.smul_mem _ hx

/-- The saturated cut spans the entire rational subspace. -/
theorem spans (hX : X ≤ Submodule.span ℚ (L : Set V)) :
    Submodule.span ℚ ((L : Set V) ∩ (X : Set V)) = X := by
  refine le_antisymm (Submodule.span_le.mpr Set.inter_subset_right) ?_
  intro x hx
  obtain ⟨n,hn,hm⟩ := denominator L (hX hx)
  have he : (n : ℚ) • x ∈ Submodule.span ℚ ((L : Set V) ∩ (X : Set V)) := by
    apply Submodule.subset_span
    exact ⟨by rw [Int.cast_smul_eq_zsmul]; exact hm, X.smul_mem _ hx⟩
  simpa only [inv_smul_smul₀ (Int.cast_ne_zero.mpr hn : (n : ℚ) ≠ 0)]
    using (Submodule.span ℚ ((L : Set V) ∩ (X : Set V))).smul_mem (n : ℚ)⁻¹ he

end OddZeta.V3.Character.Cube.Suspension.Lattice

#lint+ docBlameThm
