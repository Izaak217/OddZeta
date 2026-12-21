module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticSpace

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.ByContra

/-! # Infinitesimal symplectic directions · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Compact

open Module Symplectic
variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- Nondegeneracy in the second variable. -/
def Perfect (P : Form K V) : Prop := ∀ y, (∀ x, P.ψ x y = 0) → y = 0

/-- Symplectic Lie algebra condition, in symmetric bilinear form. -/
def Infinitesimal (P : Form K V) (A : End K V) : Prop :=
  ∀ x y, P.ψ x (A y) = P.ψ y (A x)

/-- Tangent vector of a symplectic transvection. -/
def T (P : Form K V) (u : V) : End K V := (P.ψ u).smulRight u

/-- Commutator of two tangent maps. -/
def comm (A B : End K V) : End K V := A * B - B * A

variable {P : Form K V} {A : End K V}

omit [CharZero K] in
/-- Evaluation of a tangent transvection. -/
theorem T_apply (P : Form K V) (u x : V) : T P u x = P.ψ u x • u := rfl

/-- Alternation from skew symmetry. -/
theorem alt (P : Form K V) (x : V) : P.ψ x x = 0 := by
  have h := P.skew x x
  linear_combination h / 2

/-- A nonzero symplectic tangent is detected by some diagonal evaluation. -/
theorem witness (nd : Perfect P) (hc : Infinitesimal P A) (hn : A ≠ 0) :
    ∃ x, P.ψ x (A x) ≠ 0 := by
  by_contra! hz
  apply hn
  ext y
  apply nd
  intro x
  have h := hz (x+y)
  simp only [map_add,LinearMap.add_apply,hz,hc y x] at h
  linear_combination h / 2

/-- A double bracket isolates a rank-one map. -/
theorem double (P : Form K V) (x : V) (A : End K V) :
    comm (T P x) (comm (T P x) A) = (-(2:K) * P.ψ x (A x)) • T P x := by
  ext y
  simp only [comm,LinearMap.sub_apply,mul_apply_eq_comp,LinearMap.smul_apply,T_apply,
    map_sub,map_smul,alt,smul_smul,zero_smul,map_zero,
    sub_zero]
  module

omit [CharZero K] in
/-- A second direction is detected whenever it pairs nontrivially with the first. -/
theorem across {x y : V} (h : P.ψ x y ≠ 0) : P.ψ y (T P x y) ≠ 0 := by
  rw [T_apply,map_smul,smul_eq_mul,P.skew y x]
  exact mul_ne_zero h (neg_ne_zero.mpr h)

omit [CharZero K] in
/-- Rank-one tangent of a nonzero vector. -/
theorem t_ne (nd : Perfect P) {x : V} (h : x ≠ 0) : T P x ≠ 0 := by
  intro ht
  apply h
  apply nd
  intro y
  have he := DFunLike.congr_fun ht y
  rw [T_apply,LinearMap.zero_apply,smul_eq_zero] at he
  rw [P.skew y x,(he.resolve_right h),neg_zero]

end OddZeta.V3.Compact

#lint+ docBlameThm
