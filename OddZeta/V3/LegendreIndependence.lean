module

import Batteries.Tactic.Lint
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreIndependence · v3.0.0

A group-theoretic independence criterion, including the torsion shift
used when the path starts at a finite branch point.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


open Finset

variable {I A : Type*} [AddCommGroup A] {P : I → A}

/-- An integral linear combination can be torsion only if all its
coefficients on its finite index set vanish. -/
def IndependentModTorsion (P : I → A) : Prop :=
  ∀ (s : Finset I) (a : I → ℤ), IsOfFinAddOrder (∑ i ∈ s, a i • P i) →
    ∀ i ∈ s, a i = 0

/-- This criterion is exactly linear independence over the integers
in the original group, even when that group contains torsion. -/
theorem independent_iff : IndependentModTorsion P ↔ LinearIndependent ℤ P := by
  rw [linearIndependent_iff']
  constructor
  · intro h s a he
    apply h s a
    rw [he]
    exact isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨1,one_ne_zero,one_smul _ _⟩
  intro h s a he i hi
  obtain ⟨n,hn,hz⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp he
  rw [Finset.smul_sum] at hz
  simp_rw [← mul_smul] at hz
  exact (mul_eq_zero.mp (h s (fun j => n*a j) hz i hi)).resolve_left hn

/-- Finite sign separation and infinite order suffice for independence.
Only the sign change at one specified index is needed on each finite list. -/
theorem independent_of_actions (hn : ∀ i, ¬IsOfFinAddOrder (P i))
    (ha : ∀ s : Finset I, ∀ i ∈ s, ∃ σ : A →+ A,
      σ (P i) = -P i ∧ ∀ j ∈ s, j ≠ i → σ (P j) = P j) :
    IndependentModTorsion P := by
  classical
  rw [independent_iff,linearIndependent_iff']
  intro s a he i hi
  obtain ⟨σ,hσ,hrest⟩ := ha s i hi
  have hsum : (∑ j ∈ s, a j • (P j - σ (P j))) = 0 := by
    have hm := congrArg σ he
    rw [map_sum,map_zero] at hm
    simp_rw [map_zsmul] at hm
    simp_rw [smul_sub]
    rw [sum_sub_distrib,he,hm,sub_zero]
  rw [sum_eq_single_of_mem i hi] at hsum
  · by_contra hne
    apply hn i
    refine isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨a i * 2,mul_ne_zero hne (by decide),?_⟩
    rw [hσ,sub_neg_eq_add] at hsum
    rw [mul_smul,show (2:ℤ) = 1+1 by decide,add_smul,one_smul]
    exact hsum
  intro j hj hji
  rw [hrest j hj hji,sub_self,smul_zero]

/-- Translating the points by a common two-torsion point preserves
independence. This applies to the endpoint Q at zero. -/
theorem IndependentModTorsion.sub_two (h : IndependentModTorsion P)
    {Q : A} (hQ : (2:ℤ) • Q = 0) :
    IndependentModTorsion (fun i => P i - Q) := by
  rw [independent_iff,linearIndependent_iff']
  intro s a he i hi
  have hsum := congrArg (fun y : A => (2:ℤ) • y) he
  rw [Finset.smul_sum,smul_zero] at hsum
  have hn : (2:ℤ) • (∑ j ∈ s, a j • P j) = 0 := by
    rw [Finset.smul_sum,← hsum]
    apply sum_congr rfl
    intro j _
    rw [smul_comm (2:ℤ),smul_comm (2:ℤ),smul_sub,hQ,sub_zero]
  exact h s a (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨2,by decide,hn⟩) i hi


end OddZeta.V3.Legendre

#lint+ docBlameThm
