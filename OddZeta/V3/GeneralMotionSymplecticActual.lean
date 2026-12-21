module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticDyadic

/-! # Actual transvections after finite restriction · v3.0.0

Take independent positive powers for each lattice vector, first for
the arithmetic image and again for the subgroup under consideration.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Sp T slide slide_apply slide_mem)

variable {W : Type} [AddCommGroup W] [Module ℚ_[2] W]
    {B₀ : Form ℚ_[2] W} {Λ : Set W}

/-- The power parameter of the unit integral slide is its exponent. -/
theorem integralSlide_pow (B₀ : Form ℚ_[2] W) (x : W) (n : ℕ) (y : W) :
    (integralSlide B₀ x 1 ^ n) y = slide B₀ x (n:ℚ_[2]) y := by
  induction n with
  | zero =>
    rw [pow_zero,one_apply_eq_self,Nat.cast_zero,slide_apply,zero_mul,zero_smul,add_zero]
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,integralSlide_apply,PadicInt.coe_one,
      slide_apply,slide_apply,map_add,map_smul,Compact.alt,smul_zero,add_zero,
      Nat.cast_succ,slide_apply,add_mul,add_smul,add_assoc]

variable {Γ : Type} [Group Γ] {Φ : Γ →* (W ≃ₗ[ℚ_[2]] W)} {H : Subgroup Γ}

/-- A positive power of every unit transvection occurs in the restricted
arithmetic group. Normality of the restriction is not needed. -/
theorem actual_slide (B : Polarized B₀ Λ)
    (index : Φ.range.relIndex (integralGroup B₀ Λ) ≠ 0)
    (hH : H.index ≠ 0) {x : W} (hx : x ∈ Λ) :
    ∃ g : H, ∃ n : ℕ, 0 < n ∧ ∀ y, Φ g.val y = slide B₀ x (n:ℚ_[2]) y := by
  obtain ⟨n,hn,_,hg⟩ := Φ.range.exists_pow_mem_of_relIndex_ne_zero index (B.slide_group hx 1)
  obtain ⟨g,he⟩ := hg.1
  obtain ⟨m,hm,_,hs⟩ := H.exists_pow_mem_of_index_ne_zero hH g
  refine ⟨⟨g^m,hs⟩,n*m,Nat.mul_pos hn hm,fun y => ?_⟩
  change Φ (g^m) y = _
  rw [map_pow,he,← pow_mul,integralSlide_pow]
end OddZeta.V3.Symplectic

#lint+ docBlameThm
