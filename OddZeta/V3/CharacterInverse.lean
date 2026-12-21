module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterSigns
public import OddZeta.V3.CharacterBernoulli
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Full-rank opposite-argument inversion · v3.0.0

Each row of the inverse transform is defined over the algebraic numbers
and can be used unchanged over a field containing the Tate period. This
lets us adjoin the logarithmic family before making the affine change.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Distribution

open Finset DirichletCharacter HurwitzZeta
open scoped Classical

variable {m w : ℕ} [NeZero m] (R : IntermediateField AlgNumbers ℂ)

/-- The inverse row at the original representative. -/
def inverse (a : (ZMod m)ˣ) (χ : Band m w) : R :=
  algebraMap AlgNumbers R
    ((⟨χ.val a, char_mem χ.val a⟩ : AlgNumbers) * scalar χ / (m.totient : AlgNumbers))

/-- Numerical value of the algebraic row. -/
theorem inverse_eq (a : (ZMod m)ˣ) (χ : Band m w) :
    (inverse R a χ : ℂ) = χ.val a * (scalar χ : ℂ) / m.totient := by
  change algebraMap R ℂ (inverse R a χ) = _
  rw [inverse, ← IsScalarTower.algebraMap_apply, map_div₀, map_mul, map_natCast]
  rfl

/-- The inverse rows give the projected values without an additive error. -/
theorem projected_eq (a : (ZMod m)ˣ) (hw : 1 < w) :
    projected w a.val = ∑ χ : Band m w, inverse R a χ • (index hw χ).value := by
  have he := inversion a w
  simp_rw [response_eq hw, ← mul_assoc] at he
  have hn : (m.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos m)).ne'
  simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, inverse_eq,
    div_mul_eq_mul_div, ← sum_div, he, mul_div_cancel_left₀ _ hn]

/-- Rational and Tate coefficient of the affine part. -/
def affine (h : tau ∈ R) (w : ℕ) (a : (ZMod m)ˣ) : R :=
  (tateCorrection w a.val : R) * (⟨tau, h⟩ : R) ^ w

/-- Inverting the full matrix, including the Tate term. -/
theorem unprojected_eq (h : tau ∈ R) (a : (ZMod m)ˣ) (hw : 1 < w) :
    expZeta (ZMod.toAddCircle a.val) w =
      algebraMap R ℂ (affine R h w a) + ∑ χ : Band m w, inverse R a χ • (index hw χ).value := by
  rw [unproject a.val hw, projected_eq R a hw, add_comm, affine, map_mul, map_ratCast,
    map_pow, IntermediateField.algebraMap_apply]

variable {I : Type} [Fintype I]

/-- Restriction to matching characters separates any list of distinct
representatives with no opposite pair. -/
theorem signs_unique (a : I → (ZMod m)ˣ) (hi : Function.Injective a)
    (ha : ∀ i j, a i ≠ -a j) (c : I → ℂ)
    (h : ∀ χ : Band m w, ∑ i, c i * χ.val (a i) = 0) (i : I) : c i = 0 := by
  have he : (-1 : ℂ) ^ (w-1) * (-1 : ℂ) ^ (w-1) = 1 := by
    rw [← pow_two, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  apply parity_unique a hi ha c ((-1 : ℂ) ^ (w-1)) _ i
  intro χ
  by_cases hh : χ (-1) = (-1 : ℂ) ^ (w-1)
  · have hz : ∑ i, c i * χ (a i) = 0 := h ⟨χ, hh⟩
    have hm (i : I) : (-1 : ℂ) ^ (w-1) * χ (-(a i).val) = χ (a i) := by
      rw [← neg_one_mul (a i).val, map_mul, hh, ← mul_assoc, he, one_mul]
    simp only [hm, mul_add, sum_add_distrib, hz, add_zero]
  · apply sum_eq_zero
    intro j _
    rw [← neg_one_mul (a j).val, map_mul, opposite hh, ← mul_assoc, mul_neg, he]
    ring

/-- Full row rank of the numerical inverse, over every intermediate field. -/
theorem inverse_independent (a : I → (ZMod m)ˣ) (hi : Function.Injective a)
    (ha : ∀ i j, a i ≠ -a j) (hw : 1 < w) :
    LinearIndependent R (fun i => inverse R (a i) (w := w)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hh (χ : Band m w) : ∑ i, (c i : ℂ) * χ.val (a i) = 0 := by
    have he := congrArg (algebraMap R ℂ) (congrFun hc χ)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, map_sum, map_mul,
      map_zero, IntermediateField.algebraMap_apply, inverse_eq, ← mul_div_assoc,
      ← mul_assoc, ← sum_div, ← sum_mul] at he
    have hn : (m.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos m)).ne'
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right hn)).resolve_right
      (fun h => scalar_ne hw χ (Subtype.ext h))
  intro i
  exact Subtype.ext (signs_unique a hi ha _ hh i)

end OddZeta.V3.Character.Distribution

#lint+ docBlameThm

