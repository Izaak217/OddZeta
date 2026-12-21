module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticIntegral
public import OddZeta.V3.CompactSlide

/-! # Integral slides on a marked dyadic lattice · v3.0.0

Integral values of the pairing suffice for these elementary motions.
The argument does not require surjectivity modulo two.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Sp T slide slide_apply slide_mem)

variable {W : Type} [AddCommGroup W] [Module ℚ_[2] W]
    {B₀ : Form ℚ_[2] W} {Λ : Set W}

/-- The lattice is a module over the valuation ring, and the fixed
alternating form takes integral values on it. -/
structure Polarized (B₀ : Form ℚ_[2] W) (Λ : Set W) : Prop where
  /-- The lattice contains zero. -/
  zero : 0 ∈ Λ
  /-- The lattice is additively closed. -/
  add : ∀ {x y}, x ∈ Λ → y ∈ Λ → x+y ∈ Λ
  /-- Integral scalar multiplication. -/
  stable : ∀ (a : ℤ_[2]) x, x ∈ Λ → (a:ℚ_[2]) • x ∈ Λ
  /-- Integral pairing on the lattice. -/
  pairing : ∀ {x y}, x ∈ Λ → y ∈ Λ → ∃ a : ℤ_[2], (a:ℚ_[2]) = B₀.ψ x y

/-- The linear equivalence of a slide with integral parameter. -/
def integralSlide (B₀ : Form ℚ_[2] W) (x : W) (a : ℤ_[2]) : W ≃ₗ[ℚ_[2]] W where
  toLinearMap := slide B₀ x (a:ℚ_[2])
  invFun := slide B₀ x ((-a:ℤ_[2]):ℚ_[2])
  left_inv y := by
    rw [PadicInt.coe_neg]
    exact DFunLike.congr_fun (Compact.slide_inv B₀ x (a:ℚ_[2])) y
  right_inv y := by
    have he := Compact.slide_inv B₀ x (-(a:ℚ_[2]))
    rw [neg_neg] at he
    rw [PadicInt.coe_neg]
    exact DFunLike.congr_fun he y

/-- The equivalence agrees with the specified endomorphism. -/
theorem integralSlide_apply (B₀ : Form ℚ_[2] W) (x : W) (a : ℤ_[2]) (y : W) :
    integralSlide B₀ x a y = slide B₀ x (a:ℚ_[2]) y := rfl

namespace Polarized

variable (B : Polarized B₀ Λ)

include B in
/-- Integrality of the pairing controls the displacement. -/
theorem slide_integral {x : W} (hx : x ∈ Λ) (a : ℤ_[2]) :
    Integral B₀ Λ (integralSlide B₀ x a) := by
  refine ⟨fun y hy => ?_,1,fun y z => ?_⟩
  · obtain ⟨b,hb⟩ := B.pairing hx hy
    rw [integralSlide_apply,slide_apply,← hb,← PadicInt.coe_mul]
    exact B.add hy (B.stable _ _ hx)
  · rw [PadicInt.coe_one,one_mul]
    exact slide_mem B₀ x _ y z

include B in
/-- Both directions of the transvection preserve the integral lattice. -/
theorem slide_group {x : W} (hx : x ∈ Λ) (a : ℤ_[2]) :
    integralSlide B₀ x a ∈ integralGroup B₀ Λ :=
  ⟨B.slide_integral hx a,B.slide_integral hx (-a)⟩

end Polarized
end OddZeta.V3.Symplectic

#lint+ docBlameThm
