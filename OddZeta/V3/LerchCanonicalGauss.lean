module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchCanonicalFinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparison of the two Gauss conventions and primitive conductor boundaries · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Canonical

open Finset
open scoped Classical

open Primitive Abelian Alternating

open ZMod

variable {m : ℕ} [NeZero m] {χ : DirichletCharacter ℂ m}

/-- The normalized DFT uses a negative additive phase. With the inverse
character in the Gauss sum this is the coefficient of the positive phase.
The formula includes conductor one and every nonunit frequency. -/
theorem normalized_gauss (hχ : χ.IsPrimitive) (j : ZMod m) :
    coefficients m χ j = χ⁻¹ j / Character.gauss χ := by
  let g := fun a : ZMod m ↦ χ⁻¹ a / Character.gauss χ
  have he : dft.symm g = (m : ℂ)⁻¹ • (χ : ZMod m → ℂ) := by
    funext k
    rw [invDFT_apply,Pi.smul_apply]
    congr 1
    calc
      _ = (∑ a : (ZMod m)ˣ, χ⁻¹ a * stdAddChar (k * a.val)) / Character.gauss χ := by
        rw [Finset.sum_div]
        symm
        refine Fintype.sum_of_injective Units.val Units.val_injective _ _ ?_ ?_
        · intro a ha
          have hn : ¬IsUnit a := fun h ↦ ha ⟨h.unit,h.unit_spec⟩
          simp only [g,MulChar.map_nonunit _ hn,zero_div,smul_zero]
        · intro a
          dsimp only [g]
          rw [smul_eq_mul,mul_comm k a.val,mul_comm (χ⁻¹ a.val),mul_div_assoc]
      _ = _ := by rw [Character.gauss_frequency hχ,mul_div_cancel_right₀ _ (Character.gauss_ne hχ)]
  have ht := congrArg dft he
  rw [LinearEquiv.apply_symm_apply,_root_.map_smul] at ht
  exact (congrFun ht j).symm

/-- Both phase conventions have exactly the same normalization, without
an additional sign for odd characters. -/
theorem gauss_conventions (hχ : χ.IsPrimitive) (a : (ZMod m)ˣ) :
    (m : ℂ)⁻¹ * (χ⁻¹ (-a.val) * gaussSum χ stdAddChar) =
      (Character.coefficient χ a : ℂ) := by
  rw [← hχ.fourierTransform_eq_inv_mul_gaussSum,← coefficients_apply,normalized_gauss hχ]
  rfl

/-- The support is exactly the primitive additive frequencies. -/
theorem support (hχ : χ.IsPrimitive) (a : ZMod m) :
    coefficients m χ a ≠ 0 ↔ IsUnit a := by
  rw [normalized_gauss hχ]
  constructor
  · intro h
    by_contra hn
    exact h (by rw [MulChar.map_nonunit _ hn,zero_div])
  · intro h
    exact div_ne_zero (h.map χ⁻¹).ne_zero (Character.gauss_ne hχ)

/-- A primitive modulus is one or at least three. In fact all moduli
congruent to two modulo four are excluded. -/
theorem conductor_cases (i : Index) : i.f = 1 ∨ 3 ≤ i.f := by
  have hp := i.hf
  rcases index_allowed i with ⟨n,hn⟩|hd <;> omega

/-- The numerical Lerch row over units only, using exactly the same
algebraic Gauss weights as the primitive comparison system. -/
theorem primitive_synthesis (i : Index) :
    i.value = (i.level : ℂ) ^ (i.k - 1) * (radial i.p i.level ^ i.h)⁻¹ *
      ∑ a : (ZMod i.f)ˣ, ∑ r : ZMod i.level,
        (Character.coefficient i.χ a : ℂ) * (phaseRoot a.val r ^ i.h)⁻¹ *
          li (radial i.p i.level * phaseRoot a.val r) i.k := by
  rw [i.value_eq_li_sum]
  congr 1
  symm
  refine Fintype.sum_of_injective Units.val Units.val_injective _ _ ?_ ?_
  · intro a ha
    have hn : ¬IsUnit a := fun h ↦ ha ⟨h.unit,h.unit_spec⟩
    simp only [Boundary.primitive_support i.prim a hn,zero_mul,sum_const_zero]
  · intro a
    simp_rw [normalized_gauss i.prim]
    rfl

end OddZeta.V3.Lerch.Canonical
end

#lint+ docBlameThm
