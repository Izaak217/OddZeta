module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSign
public import OddZeta.V3.GeneralMotionDynamics
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-! # Commutators with arbitrary old coordinates · v3.0.0

No arithmetic element with prescribed action on the old systems
is chosen. The first commutator has a known compact displacement.
In a second commutator the two unknown central coordinates cancel.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

open Module

variable {Γ K A V X Z : Type} [Group Γ] [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [AddCommGroup X] [Module K X]
    [AddCommGroup Z] [Module K Z]

/-- A commutator in the indicated order. -/
def word (a b : Γ) : Γ := a*b*a⁻¹*b⁻¹

/-- Swap the factors back by left multiplication with their commutator. -/
theorem word_swap (a b : Γ) : word a b * (b*a) = a*b := by
  unfold word
  group

/-- The image vanishes whenever the two projected factors commute. -/
theorem word_one {M : Type} [Monoid M] (π : Γ →* M) (a b : Γ)
    (h : π a * π b = π b * π a) : π (word a b) = 1 := by
  rw [word,map_mul,map_mul,map_mul,h,mul_assoc (π b),← map_mul,mul_inv_cancel,
    map_one,mul_one,← map_mul,mul_inv_cancel,map_one]

/-- A commutator is always trivial on the Tate line. -/
theorem word_tate (τ : Γ →* Kˣ) (a b : Γ) :
    τ (word a b) = 1 := word_one τ a b (mul_comm _ _)

variable {ρ : Γ →* End K V} {τ : Γ →* Kˣ} {R : Γ →* End K X}
    {x : Γ → X} {z : Γ → Z} {B : X →ₗ[K] X →ₗ[K] Z}

/-- Identity on the compact action gives identity on each copy. -/
theorem Copies.fixed (C : Copies ρ R) {g : Γ} (hg : ρ g = 1) : R g = 1 := by
  rw [← C.action,hg,C.unit]

/-- The commutator with a compact kernel element remains in that kernel. -/
theorem word_kernel (τ : Γ →* Kˣ) (a b : Γ) (hb : ρ b = 1) :
    word a b ∈ pureKernel ρ τ :=
  ⟨word_one ρ a b (by rw [hb,mul_one,one_mul]),word_tate τ a b⟩

namespace Dynamics

variable (D : Dynamics R τ x z B)
include D

/-- The commutator formula on the first relative coordinates. -/
theorem first_word (a b : Γ) (h : R a * R b = R b * R a) :
    x (word a b) = (x a + R a (x b)) - (x b + R b (x a)) := by
  have he := D.first (word a b) (b*a)
  rw [word_swap,D.first a b,D.first b a,word_one R a b h,one_apply_eq_self] at he
  exact eq_sub_of_add_eq he.symm

/-- The compact displacement of a commutator against a compact kernel element. -/
theorem moved (a b : Γ) (hb : R b = 1) :
    x (word a b) = R a (x b) - x b := by
  rw [D.first_word a b (by rw [hb,mul_one,one_mul]),hb,one_apply_eq_self]
  abel

/-- A commutator inside the compact and Tate kernel has zero first coordinate. -/
theorem fixed_word (a b : Γ) (ha : R a = 1) (hb : R b = 1) :
    x (word a b) = 0 := by
  rw [D.moved a b hb,ha,one_apply_eq_self,sub_self]

/-- Its central reading is independent of the two original central coordinates. -/
theorem second_word (a b : Γ) (ha : R a = 1) (hb : R b = 1)
    (hta : τ a = 1) (htb : τ b = 1) :
    z (word a b) = B (x a) (x b) - B (x b) (x a) := by
  have he := D.second (word a b) (b*a)
  rw [word_swap,D.second a b,D.second b a,D.fixed_word a b ha hb,word_tate,
    ha,hb,hta,htb,Units.val_one,one_smul,one_smul,one_smul,one_apply_eq_self,
    one_apply_eq_self,map_zero,LinearMap.zero_apply,add_zero] at he
  rw [eq_sub_of_add_eq he.symm]
  abel

end Dynamics
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
