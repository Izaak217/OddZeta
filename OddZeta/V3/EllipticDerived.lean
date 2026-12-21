module

import Batteries.Tactic.Lint
public import OddZeta.V3.EllipticTranslations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! # Nontrivial linear action arbitrarily far down the derived series · v3.0.0

A conjugate of a matrix by an upper unipotent lies in the same normal
subgroup. Commuting it with the original matrix gives an element of the
next derived subgroup. The lower left entry is detected using the
second rows of two products, without division by any determinant.
At least one of two upper unipotent parameters works.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Elliptic

open scoped commutatorElement

variable {Γ K I : Type} [Group Γ] [Field K] {ρ : Action Γ K I}

/-- The lower left entry. -/
def lower (A : V K ≃ₗ[K] V K) := (A (1,0)).2

/-- Coordinate formula in the two generators. -/
theorem columns (A : V K ≃ₗ[K] V K) (x : V K) :
    A x = (x.1 * (A (1,0)).1 + x.2 * (A (0,1)).1,
      x.1 * (A (1,0)).2 + x.2 * (A (0,1)).2) := by
  have he : x = x.1 • ((1,0) : V K) + x.2 • ((0,1) : V K) := by
    ext <;> simp
  conv_lhs => rw [he, map_add, map_smul, map_smul]
  rfl

/-- A vanishing lower left entry in the commutator forces proportional
second rows in the products in the two possible orders. -/
theorem comm_minor (A B : V K ≃ₗ[K] V K) (hz : lower ⁅A,B⁆ = 0) :
    (A (B (1,0))).2 * (B (A (0,1))).2 - (A (B (0,1))).2 * (B (A (1,0))).2 = 0 := by
  have he (x : V K) :
      (A (B x)).2 = (B (A x)).2 * (⁅A,B⁆ ((0,1) : V K)).2 := by
    have hh : ⁅A,B⁆ * (B*A) = A*B := by simp [commutatorElement_def, mul_assoc]
    have hv : ⁅A,B⁆ (B (A x)) = A (B x) := DFunLike.congr_fun hh x
    change (⁅A,B⁆ ((1,0) : V K)).2 = 0 at hz
    rw [← hv, columns ⁅A,B⁆, hz, mul_zero, zero_add]
  rw [he (1,0), he (0,1)]
  ring

/-- The polynomial controlling the second-row minor after conjugation. -/
def obstruction (A : V K ≃ₗ[K] V K) (t : K) : K :=
  (A (1,0)).1 ^ 2 + 2 * (A (0,1)).1 * lower A + (A (0,1)).2 ^ 2 - lower A ^ 2 * t ^ 2

/-- Explicit polynomial test for the commutator to be upper triangular. -/
theorem comm_obstruction (A U : V K ≃ₗ[K] V K) {t : K}
    (hu : ∀ x, U x = (x.1+t*x.2, x.2))
    (hz : lower ⁅A,U*A*U⁻¹⁆ = 0) : lower A ^ 2 * t * obstruction A t = 0 := by
  have hv (x : V K) : U⁻¹ x = (x.1-t*x.2, x.2) := by
    apply U.injective
    rw [← mul_apply_eq_comp U, mul_inv_cancel, hu, sub_add_cancel]
    rfl
  have hm := comm_minor A (U*A*U⁻¹) hz
  have hb (x : V K) : (U*A*U⁻¹) x =
      ((A (x.1-t*x.2, x.2)).1 + t * (A (x.1-t*x.2, x.2)).2,
        (A (x.1-t*x.2, x.2)).2) := by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hu, hv]
  let p : K := (A (1,0)).1
  let q : K := (A (0,1)).1
  let r : K := (A (1,0)).2
  let s : K := (A (0,1)).2
  let M (x : V K) : V K := (x.1*p+x.2*q, x.1*r+x.2*s)
  have hc : (⇑A : V K → V K) = M := funext (columns A)
  simp only [hb, hc, M] at hm
  change r^2*t*(p^2+2*q*r+s^2-r^2*t^2) = 0
  linear_combination hm

variable [CharZero K]

/-- One of two conjugates produces a commutator with nonzero lower left entry. -/
theorem comm_pair (A U : V K ≃ₗ[K] V K) {t : K} (hr : lower A ≠ 0) (ht : t ≠ 0)
    (hu : ∀ x, U x = (x.1+t*x.2, x.2)) :
    lower ⁅A,U*A*U⁻¹⁆ ≠ 0 ∨ lower ⁅A,(U*U)*A*(U*U)⁻¹⁆ ≠ 0 := by
  by_cases h : lower ⁅A,U*A*U⁻¹⁆ = 0
  · right
    intro h'
    have hu' (x : V K) : (U*U) x = (x.1+(t+t)*x.2, x.2) := by
      rw [mul_apply_eq_comp, hu, hu, add_mul, add_assoc]
    have ht' : t+t ≠ 0 := by rw [← two_mul]; exact mul_ne_zero (by norm_num) ht
    have ho := (mul_eq_zero.mp (comm_obstruction A U hu h)).resolve_left
      (mul_ne_zero (pow_ne_zero 2 hr) ht)
    have ho' := (mul_eq_zero.mp (comm_obstruction A (U*U) hu' h')).resolve_left
      (mul_ne_zero (pow_ne_zero 2 hr) ht')
    have he : 3 * (lower A)^2 * t^2 = 0 := by
      unfold obstruction at ho ho'
      linear_combination ho - ho'
    exact (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hr)) (pow_ne_zero _ ht)) he
  · exact Or.inl h

/-- Every curve still has a nontrivial lower left entry somewhere in
each term of the derived series. -/
theorem derived_active (ho : OpenImage ρ) (i : I) (n : ℕ) :
    ∃ g ∈ Subgroup.derivedSeries Γ n, lower (ρ i g) ≠ 0 := by
  induction n with
  | zero =>
    obtain ⟨g,a,ha,hg⟩ := ho.lower i
    refine ⟨g,Subgroup.mem_top _,?_⟩
    simpa [lower, hg.1] using ha
  | succ n ih =>
    obtain ⟨g,hg,hr⟩ := ih
    obtain ⟨u,t,ht,hu⟩ := ho.upper i
    have hm (v : Γ) : ⁅g,v*g*v⁻¹⁆ ∈ Subgroup.derivedSeries Γ (n+1) :=
      Subgroup.commutator_mem_commutator hg
        ((Subgroup.derivedSeries_normal Γ n).conj_mem g hg v)
    rcases comm_pair _ _ hr ht hu.1 with h|h
    · refine ⟨_,hm u,?_⟩
      simpa only [map_commutatorElement, map_mul, map_inv] using h
    · refine ⟨_,hm (u*u),?_⟩
      simpa only [map_commutatorElement, map_mul, map_inv] using h

end OddZeta.V3.Elliptic

#lint+ docBlameThm
