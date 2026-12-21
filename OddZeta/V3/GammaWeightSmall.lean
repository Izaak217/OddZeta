module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightTranslation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The integral, half-integral and polar arguments · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical

/-- The unique numerator of level two. -/
def half : Num 2 := ⟨1,by simp⟩

/-- There is no interior numerator at level one. -/
theorem empty_one (a : Num 1) : False :=
  (lt a).not_ge (pos a)

/-- The half-integer is the only interior numerator of level two. -/
theorem eq_half (a : Num 2) : a = half := by
  have := pos a
  have := lt a
  apply Subtype.ext
  change a.val = 1
  omega

/-- The entire odd weight at level two is zero. -/
theorem half_zero (a : Num 2) : H a = 0 := by
  rw [eq_half a]
  funext u
  have hu : u = 1 := Subsingleton.elim _ _
  rw [hu,H]
  decide

/-- Reflection gives the square of the half-integer period exactly. -/
theorem half_square : gamma half ^ 2 = (Real.pi : ℂ) := by
  have h := Complex.Gamma_mul_Gamma_one_sub (1/2)
  rw [show 1 - (1/2 : ℂ) = 1/2 by norm_num,← pow_two,mul_one_div,
    Complex.sin_pi_div_two,div_one] at h
  change Complex.Gamma ((1 : ℕ) / (2 : ℕ) : ℂ) ^ 2 = _
  simpa using h

/-- At level two the Tate-normalized period is already rational. -/
theorem half_normalized (a : Num 2) : Y a = -1/4 := by
  rw [eq_half a,Y,pow_mul,half_square,tau,mul_pow,Complex.I_sq]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

/-- A half-integral nonpole has Gamma square a nonzero rational multiple
of the circular constant. -/
theorem half_integer {x : ℚ} (hx : Nonpole x) (hd : x.den = 2) :
    ∃ c : ℚ, c ≠ 0 ∧ Complex.Gamma (x : ℂ) ^ 2 = (c : ℂ) * Real.pi := by
  have h := reduce hx (by omega)
  rw [hd] at h
  obtain ⟨a,c,hc,hv⟩ := h
  refine ⟨c^2,pow_ne_zero _ hc,?_⟩
  rw [hv,eq_half a,mul_pow,half_square,Rat.cast_pow]

/-- Lean totalizes the meromorphic Gamma function at the poles. Those
zero values are never inserted into the nonzero Laurent families. -/
theorem pole_iff (x : ℚ) : Complex.Gamma (x : ℂ) = 0 ↔ ¬Nonpole x := by
  constructor
  · exact fun he hx ↦ hx.gamma_ne he
  · intro h
    unfold Nonpole at h
    push Not at h
    obtain ⟨n,rfl⟩ := h
    rw [Rat.cast_neg,Rat.cast_natCast,Complex.Gamma_neg_nat_eq_zero]

end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
