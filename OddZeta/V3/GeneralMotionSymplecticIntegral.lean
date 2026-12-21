module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticSpace
public import OddZeta.V3.EllipticLattice
public import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Ring

/-! # Genuine dyadic homotheties in the compact projection · v3.0.0

Finite relative index of the arithmetic image in the integral
similitude group gives actual powers of three. Only the lattice
and the compact action enter here, independently of the old projection.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module

variable {W : Type} [AddCommGroup W] [Module ℚ_[2] W]
    {P : Form ℚ_[2] W} {Λ : Set W}

/-- A compact similitude preserving the specified lattice in the forward
direction, with integral multiplier. -/
def Integral (P : Form ℚ_[2] W) (Λ : Set W) (m : W ≃ₗ[ℚ_[2]] W) : Prop :=
  (∀ x ∈ Λ, m x ∈ Λ) ∧
  ∃ a : ℤ_[2], ∀ x y, P.ψ (m x) (m y) = (a : ℚ_[2]) * P.ψ x y

/-- Both integrality conditions hold on the identity. -/
theorem Integral.one : Integral P Λ 1 :=
  ⟨fun _ h => h,1,fun x y => by rw [PadicInt.coe_one,one_mul]; rfl⟩

/-- Composition multiplies the integral multipliers. -/
theorem Integral.mul {m n : W ≃ₗ[ℚ_[2]] W} (hm : Integral P Λ m) (hn : Integral P Λ n) :
    Integral P Λ (m*n) := by
  obtain ⟨h₁,a,ha⟩ := hm
  obtain ⟨h₂,b,hb⟩ := hn
  refine ⟨fun x hx => h₁ _ (h₂ _ hx),a*b,fun x y => ?_⟩
  rw [mul_apply_eq_comp,mul_apply_eq_comp,ha,hb,PadicInt.coe_mul,mul_assoc]

/-- The full integral symplectic similitude group in the marked rational space. -/
def integralGroup (P : Form ℚ_[2] W) (Λ : Set W) : Subgroup (W ≃ₗ[ℚ_[2]] W) where
  carrier := {m | Integral P Λ m ∧ Integral P Λ m⁻¹}
  one_mem' := ⟨Integral.one,by rw [inv_one]; exact Integral.one⟩
  mul_mem' := fun hm hn => ⟨hm.1.mul hn.1,by rw [mul_inv_rev]; exact hn.2.mul hm.2⟩
  inv_mem' := fun hm => ⟨hm.2,by rw [inv_inv]; exact hm.1⟩

/-- A dyadic unit as a linear homothety of any dimension. -/
def unitAction (W : Type) [AddCommGroup W] [Module ℚ_[2] W] (a : ℤ_[2]ˣ) :
    W ≃ₗ[ℚ_[2]] W :=
  LinearEquiv.smulOfUnit (Units.map (PadicInt.Coe.ringHom (p := 2)).toMonoidHom a)

/-- Action of the integral unit in the rational vector space. -/
theorem unitAction_apply (a : ℤ_[2]ˣ) (x : W) :
    unitAction W a x = ((a : ℤ_[2]) : ℚ_[2]) • x := rfl

/-- All scalar units preserve a dyadic lattice and act with integral multiplier. -/
theorem unit_integral (stable : ∀ (c : ℤ_[2]) x, x ∈ Λ → (c : ℚ_[2]) • x ∈ Λ)
    (a : ℤ_[2]ˣ) : Integral P Λ (unitAction W a) := by
  refine ⟨fun x hx => stable a x hx,(a : ℤ_[2])^2,fun x y => ?_⟩
  simp only [unitAction_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,PadicInt.coe_pow]
  ring

/-- Every integral scalar unit belongs to the full integral similitude group. -/
theorem unit_mem (stable : ∀ (c : ℤ_[2]) x, x ∈ Λ → (c : ℚ_[2]) • x ∈ Λ)
    (a : ℤ_[2]ˣ) : unitAction W a ∈ integralGroup P Λ :=
  ⟨unit_integral stable a,unit_integral stable a⁻¹⟩

/-- Powers of the scalar action are the corresponding scalar powers. -/
theorem unit_pow (a : ℤ_[2]ˣ) (n : ℕ) (x : W) :
    (unitAction W a ^ n) x = ((a : ℤ_[2]) : ℚ_[2]) ^ n • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,unitAction_apply,ih,smul_smul,pow_succ']
end OddZeta.V3.Symplectic

#lint+ docBlameThm
