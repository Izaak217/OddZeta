module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterEuler
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # The parity convolution at an arbitrary common level · v3.0.0

Orthogonality separates the representative columns directly. The
calculation includes characters induced from lower levels, preceding
any passage to motivic extension classes.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Distribution

open Finset DirichletCharacter HurwitzZeta

variable {m w : ℕ} [NeZero m]

/-- The common-level coefficient before projection. -/
def response (χ : DirichletCharacter ℂ m) (w : ℕ) : ℂ :=
  ∑ b : (ZMod m)ˣ, χ⁻¹ b * expZeta (ZMod.toAddCircle b.val) w

/-- A change of variable on the units. -/
theorem translated (χ : DirichletCharacter ℂ m) (w : ℕ) (a : (ZMod m)ˣ) :
    ∑ b : (ZMod m)ˣ, χ⁻¹ b * expZeta (ZMod.toAddCircle (a.val * b.val)) w =
      χ a * response χ w := by
  have he : χ a * χ⁻¹ a = 1 := by
    rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply a.isUnit]
  conv_rhs => rw [response, ← Equiv.sum_comp (Equiv.mulLeft a), mul_sum]
  apply sum_congr rfl
  intro b _
  simp only [show (Equiv.mulLeft a) b = a*b from rfl, Units.val_mul, map_mul, ← mul_assoc, he, one_mul]

/-- Evaluation after the two signs are paired. -/
theorem parity_sum (χ : DirichletCharacter ℂ m) (w : ℕ) (a : (ZMod m)ˣ) :
    ∑ b : (ZMod m)ˣ, χ⁻¹ b * projected w (a.val * b.val) =
      (χ a + (-1 : ℂ) ^ (w-1) * χ (-a.val)) * response χ w / 2 := by
  have hn := translated χ w (-a)
  simp only [Units.val_neg, neg_mul] at hn
  simp only [projected, ← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib]
  simp_rw [mul_left_comm (χ⁻¹ _) ((-1 : ℂ) ^ _), ← mul_sum, translated, hn]
  ring

/-- At the required sign the complete coefficient survives. -/
theorem parity_match {χ : DirichletCharacter ℂ m}
    (h : χ (-1) = (-1 : ℂ) ^ (w-1)) (a : (ZMod m)ˣ) :
    ∑ b : (ZMod m)ˣ, χ⁻¹ b * projected w (a.val * b.val) =
      χ a * response χ w := by
  have he : (-1 : ℂ) ^ (w-1) * (-1 : ℂ) ^ (w-1) = 1 := by
    rw [← pow_two, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [parity_sum, ← neg_one_mul a.val, map_mul, h, ← mul_assoc, he]
  ring

/-- Every character of complementary parity has zero coefficient. -/
theorem parity_miss {χ : DirichletCharacter ℂ m}
    (h : χ (-1) ≠ (-1 : ℂ) ^ (w-1)) (a : (ZMod m)ˣ) :
    ∑ b : (ZMod m)ˣ, χ⁻¹ b * projected w (a.val * b.val) = 0 := by
  have hs : χ (-1) ^ 2 = ((-1 : ℂ) ^ (w-1)) ^ 2 := by
    rw [← map_pow, neg_one_sq, map_one, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hn := (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left h
  have he : (-1 : ℂ) ^ (w-1) * (-1 : ℂ) ^ (w-1) = 1 := by
    rw [← pow_two, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [parity_sum, ← neg_one_mul a.val, map_mul, hn, ← mul_assoc, mul_neg, he]
  ring

variable {I : Type} [Fintype I]

/-- A relation among representative columns gives a relation against
every character, with both signs counted. -/
theorem parity_relation (a : I → (ZMod m)ˣ) (hw : 1 < w)
    (c : I → ℂ) (hc : ∀ b : (ZMod m)ˣ, ∑ i, c i * projected w ((a i).val * b.val) = 0)
    (χ : DirichletCharacter ℂ m) :
    ∑ i, c i * (χ (a i) + (-1 : ℂ) ^ (w-1) * χ (-(a i).val)) = 0 := by
  have he : ∑ b : (ZMod m)ˣ, χ⁻¹ b *
      (∑ i, c i * projected w ((a i).val * b.val)) = 0 := by simp_rw [hc, mul_zero, sum_const_zero]
  simp_rw [mul_sum, mul_left_comm (χ⁻¹ _) (c _)] at he
  rw [sum_comm] at he
  simp_rw [← mul_sum, parity_sum, ← mul_div_assoc, ← mul_assoc, ← sum_div, ← sum_mul] at he
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right (by norm_num))).resolve_right
    (euler_ne χ hw)

/-- Character orthogonality inverts the two-sign relations on any list
without repetitions or opposite pairs. -/
theorem parity_unique (a : I → (ZMod m)ˣ) (hi : Function.Injective a)
    (ha : ∀ i j, a i ≠ -a j) (c : I → ℂ) (ε : ℂ)
    (h : ∀ χ : DirichletCharacter ℂ m, ∑ i, c i * (χ (a i) + ε * χ (-(a i).val)) = 0)
    (i : I) : c i = 0 := by
  have he : ∑ χ : DirichletCharacter ℂ m,
      χ ((a i).val)⁻¹ * (∑ j, c j * (χ (a j) + ε * χ (-(a j).val))) = 0 := by
    simp_rw [h, mul_zero, sum_const_zero]
  have hs (χ : DirichletCharacter ℂ m) (j : I) (x : ℂ) :
      χ ((a i).val)⁻¹ * (c j * x) = c j * (χ ((a i).val)⁻¹ * x) := mul_left_comm _ _ _
  have ht (χ : DirichletCharacter ℂ m) (x : ℂ) :
      χ ((a i).val)⁻¹ * (ε * x) = ε * (χ ((a i).val)⁻¹ * x) := mul_left_comm _ _ _
  simp_rw [mul_sum, hs] at he
  rw [sum_comm] at he
  have hh (j : I) : (a i).val ≠ -(a j).val := fun h' => ha i j (Units.ext h')
  simp_rw [← mul_sum, mul_add, ht, sum_add_distrib,
    sum_char_inv_mul_char_eq ℂ (a i).isUnit, ← mul_sum,
    sum_char_inv_mul_char_eq ℂ (a i).isUnit, ite_eq_right (hh _), mul_zero, add_zero] at he
  classical
  have hj (j : I) : (a i).val = (a j).val ↔ i = j := Units.val_injective.eq_iff.trans hi.eq_iff
  simp only [hj, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true] at he
  exact (mul_eq_zero.mp he).resolve_right
    (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos m)).ne')

/-- Common-level projected representatives are linearly independent
as actual complex columns, over the full complex coefficient field. -/
theorem representatives (a : I → (ZMod m)ˣ) (hi : Function.Injective a)
    (ha : ∀ i j, a i ≠ -a j) (hw : 1 < w) :
    LinearIndependent ℂ (fun i (b : (ZMod m)ˣ) => projected w ((a i).val * b.val)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hr (b : (ZMod m)ˣ) : ∑ i, c i * projected w ((a i).val * b.val) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hc b
  exact parity_unique a hi ha c _ (parity_relation a hw c hr)

end OddZeta.V3.Character.Distribution

#lint+ docBlameThm

