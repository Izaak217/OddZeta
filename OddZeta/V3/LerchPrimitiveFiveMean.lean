module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveSequence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The zero mean constraint at primitive conductor five · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {I : Type} [Fintype I]

/-- A primitive character modulo five has zero total. -/
theorem five_sum_zero (χ : DirichletCharacter ℂ 5) (hχ : χ.IsPrimitive) :
    ∑ j, χ j = 0 := by
  have : Nontrivial (ZMod 5) := ⟨⟨0,1,by decide⟩⟩
  have h := Boundary.primitive_support hχ 0 (fun ht => ht.ne_zero rfl)
  rw [coefficients_apply, dft_apply] at h
  simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, one_smul] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

/-- The constant profile is its value at zero. The nonconstant
primitive profiles disappear on averaging over conductor five. -/
theorem five_profile_average (x : I → Index) (c : I → ℂ) (N h : ℕ)
    (hf : ∀ i, (x i).f ∣ 5) :
    (∑ j : ZMod 5, profile N x c h j.val) = 5 * profile N x c h 0 := by
  unfold profile
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hh : h = (x i).h
  · simp only [hh, ↓reduceIte]
    have ht (m : ℕ) [NeZero m] (χ : DirichletCharacter ℂ m)
        (hχ : χ.IsPrimitive) (hm : m ∣ 5) :
        (∑ j : ZMod 5, χ (j.val : ZMod m)) = 5 * χ (0 : ZMod m) := by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hm with rfl | rfl
      · have hz (j : ZMod 5) : (j.val : ZMod 1) = 0 := Subsingleton.elim _ _
        simp only [hz, sum_const, card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat]
      · have : Nontrivial (ZMod 5) := ⟨⟨0,1,by decide⟩⟩
        simp only [natCast_zmod_val, five_sum_zero χ hχ]
        rw [χ.map_nonunit (show ¬IsUnit (0 : ZMod 5) from fun ht => ht.ne_zero rfl), mul_zero]
    rw [← mul_sum, ← mul_sum, ht _ _ (x i).prim (hf i), Nat.cast_zero]
    ring
  · simp [hh]

/-- Integer coefficients of the order-five profile constraint. -/
def fiveWeight (j : ZMod 5) : ℂ := 1 - if j = 0 then 5 else 0

/-- The total coefficient norm is eight, and the coefficient at each
individual position has norm at least one. -/
theorem five_weight_norm : (∑ j, ‖fiveWeight j‖) = 8 ∧ ∀ j, 1 ≤ ‖fiveWeight j‖ := by
  have he (j : ZMod 5) : ‖fiveWeight j‖ = 1 + if j = 0 then 3 else 0 := by
    rw [fiveWeight]
    split
    · rw [show (1 : ℂ) - 5 = -4 by norm_num, norm_neg]
      norm_num
    · norm_num
  constructor
  · simp only [he, sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul,
      sum_ite_eq', mem_univ, ↓reduceIte]
    norm_num
  · intro j
    rw [he]
    split <;> norm_num

/-- The profile identity reads as a single vanishing weighted sum. -/
theorem five_profile_zero (x : I → Index) (c : I → ℂ) (N h : ℕ)
    (hf : ∀ i, (x i).f ∣ 5) :
    (∑ j : ZMod 5, fiveWeight j * profile N x c h j.val) = 0 := by
  simp only [fiveWeight, sub_mul, one_mul, ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq',
    mem_univ, ↓reduceIte, ZMod.val_zero, five_profile_average x c N h hf, sub_self]

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
