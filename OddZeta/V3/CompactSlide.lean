module

import Batteries.Tactic.Lint
public import OddZeta.V3.CompactTransvection

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Symplectic slides preserving earlier conditions · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Compact

open Module Symplectic
variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- A symplectic matrix. -/
def Sp (P : Form K V) : Set (End K V) :=
  { M | ∀ v w, P.ψ (M v) (M w) = P.ψ v w }

/-- A transvection of parameter a. -/
def slide (P : Form K V) (x : V) (a : K) : End K V := 1 + a • T P x

variable {P : Form K V} {M : End K V}

omit [CharZero K] in
/-- Action on a vector. -/
theorem slide_apply (P : Form K V) (x : V) (a : K) (y : V) :
    slide P x a y = y + (a * P.ψ x y) • x := by
  simp only [slide,LinearMap.add_apply,one_apply_eq_self,LinearMap.smul_apply,T_apply,smul_smul]

/-- Every slide is symplectic. -/
theorem slide_mem (P : Form K V) (x : V) (a : K) : slide P x a ∈ Sp P := by
  intro v w
  simp only [slide_apply,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
    smul_eq_mul,alt]
  rw [P.skew v x]
  ring

/-- Undo the last transvection by negating its parameter. -/
theorem slide_inv (P : Form K V) (x : V) (a : K) :
    slide P x (-a) * slide P x a = 1 := by
  ext v
  rw [mul_apply_eq_comp,slide_apply,slide_apply,map_add,map_smul,alt,smul_zero,add_zero]
  simp [neg_mul]

omit [CharZero K] in
/-- A previously fixed vector stays fixed. -/
theorem slide_fixed {w x : V} (h : P.ψ w x = 0) (a : K) :
    slide P w a x = x := by rw [slide_apply,h,mul_zero,zero_smul,add_zero]

/-- Send x to y when they are nonorthogonal. -/
theorem move {x y : V} (h : P.ψ y x ≠ 0) :
    slide P (y-x) (P.ψ y x)⁻¹ x = y := by
  rw [slide_apply,map_sub,LinearMap.sub_apply,alt,sub_zero,inv_mul_cancel₀ h,one_smul]
  abel

omit [CharZero K] in
/-- Isometries of a nondegenerate form are injective. -/
theorem sp_injective (nd : Perfect P) (m : M ∈ Sp P) : Function.Injective M := by
  intro x y h
  apply sub_eq_zero.mp
  apply nd
  intro z
  rw [map_sub,← m z x,← m z y,h,sub_self]

omit [CharZero K] in
/-- Isometries act trivially on pairings of fixed vectors with displacements. -/
theorem shift_orthogonal (m : M ∈ Sp P) (b : V) {x : V} (h : M x = x) :
    P.ψ (M b - b) x = 0 := by
  rw [map_sub,LinearMap.sub_apply,← h,m,h,sub_self]

omit [CharZero K] in
/-- Stability of the compact group under composition. -/
theorem sp_mul {N : End K V} (m : M ∈ Sp P) (n : N ∈ Sp P) : M*N ∈ Sp P :=
  fun x y => (m (N x) (N y)).trans (n x y)

end OddZeta.V3.Compact

#lint+ docBlameThm
