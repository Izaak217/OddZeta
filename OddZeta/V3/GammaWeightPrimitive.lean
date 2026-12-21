module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightBernoulli
public import OddZeta.V3.CharacterHalfRank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Odd primitive Fourier coefficients of the integral Gamma weights · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical

open Character Character.Distribution DirichletCharacter HurwitzZeta

variable {d : ℕ} {χ : DirichletCharacter ℂ d}

/-- An odd character distinguishes the signs even before imposing primitivity. -/
theorem sign_ne (ho : χ (-1) = -1) : (-1 : ZMod d) ≠ 1 := by
  intro he
  rw [he,map_one] at ho
  norm_num at ho

/-- An odd character cannot be principal. -/
theorem odd_regular (ho : χ (-1) = -1) : χ ≠ 1 := by
  intro he
  rw [he,MulChar.one_apply isUnit_one.neg] at ho
  norm_num at ho

variable [NeZero d]

/-- The scalar seen after the exact Fourier transform at the primitive
conductor, including its Gauss factor. -/
def oddScalar (χ : DirichletCharacter ℂ d) : ℂ :=
  2 * (gauss χ * χ.LFunction 1)

/-- The scalar cannot vanish, by nonvanishing at one at the primitive level. -/
theorem oddScalar_ne (hp : χ.IsPrimitive) (ho : χ (-1) = -1) :
    oddScalar χ ≠ 0 := by
  exact mul_ne_zero two_ne_zero (mul_ne_zero (gauss_ne hp)
    (by
      apply LFunction_ne_zero_of_one_le_re
      · exact Or.inl (odd_regular ho)
      · simp))

/-- The odd Bernoulli transform at one. In particular the result is
evaluated at the primitive conductor even when the eventual common
level is larger. -/
theorem odd_transform (hp : χ.IsPrimitive) (ho : χ (-1) = -1) (v : (ZMod d)ˣ) :
    (∑ x : (ZMod d)ˣ, χ⁻¹ x *
      (tau * ((d : ℂ) - 2 * ((v : ZMod d) * x.val).val) / (2 * (d : ℂ)))) =
      oddScalar χ * χ v := by
  have : Nontrivial (ZMod d) := ⟨⟨-1,1,sign_ne ho⟩⟩
  have hf : response χ 1 = gauss χ * χ.LFunction 1 := by
    rw [response,Nat.cast_one,analytic_one hp (odd_regular ho)]
  have h1 := translated χ 1 v
  have h2 := translated χ 1 (-v)
  rw [hf] at h1 h2
  simp only [Nat.cast_one] at h1 h2
  have hneg : χ (-v).val = -χ v := by
    rw [Units.val_neg,← neg_one_mul v.val,map_mul,ho,neg_one_mul]
  rw [hneg] at h2
  calc
    _ = ∑ x : (ZMod d)ˣ, χ⁻¹ x *
        (expZeta (ZMod.toAddCircle (v.val * x.val)) 1 -
          expZeta (ZMod.toAddCircle (-(v.val * x.val))) 1) := by
      apply sum_congr rfl
      intro x _
      rw [sawtooth (v.isUnit.mul x.isUnit).ne_zero]
    _ = _ := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib,h1]
      simp only [Units.val_neg,neg_mul] at h2
      rw [h2,oddScalar]
      ring

end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
