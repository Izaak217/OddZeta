module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightUnitScalar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourier inversion on the classes of exact denominator · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Exact

open Character.Distribution Submodule


open DirichletCharacter

variable {N : ℕ} [NeZero N]

/-- Complex scalar multiple of the weight attached to a unit numerator. -/
def wave (u v : (ZMod N)ˣ) := kernel N (v.val * u.val)

/-- A coefficient after translation acquires the character of the translating unit. -/
theorem translated_row (χ : DirichletCharacter ℂ N) (v : (ZMod N)ˣ) :
    ∑ x : (ZMod N)ˣ, χ⁻¹ x * wave x v = χ v * responseAt χ⁻¹ := by
  have he : χ v * χ⁻¹ v = 1 := by
    rw [← MulChar.mul_apply,mul_inv_cancel,MulChar.one_apply v.isUnit]
  conv_rhs => rw [response_units,← Equiv.sum_comp (Equiv.mulLeft v),mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [wave,show (Equiv.mulLeft v) x = v*x from rfl,Units.val_mul,map_mul,← mul_assoc,he,
    one_mul]

/-- Even characters have zero coefficients regardless of conductor. -/
theorem even_response {χ : DirichletCharacter ℂ N}
    (h : χ (-1) ≠ (-1 : ℂ) ^ (2-1 : ℕ)) : responseAt χ⁻¹ = 0 := by
  have hs : χ (-1) = 1 := by simpa using opposite (w := 2) h
  have hn := translated_row χ (-1)
  have hp := translated_row χ 1
  simp only [Units.val_one,map_one,one_mul] at hp
  have hw (x : (ZMod N)ˣ) : wave x (-1) = -wave x 1 := by
    rw [wave,wave,Units.val_neg,neg_mul,kernel,kernel,Dist.saw_odd _,mul_neg,neg_div]
  simp only [hw,mul_neg,sum_neg_distrib,Units.val_neg,Units.val_one,hs,one_mul,hp] at hn
  exact (mul_eq_zero.mp (show (2 : ℂ) * responseAt χ⁻¹ = 0 by
    rw [two_mul,← eq_neg_iff_add_eq_zero]
    exact hn.symm)).resolve_left two_ne_zero

/-- Inverse character expansion on the unit group. -/
theorem reconstruct (v : (ZMod N)ˣ) :
    ∑ χ : DirichletCharacter ℂ N, χ v * responseAt χ⁻¹ =
      (N.totient : ℂ) * kernel N v.val := by
  simp_rw [← translated_row]
  rw [sum_comm]
  have hh (b : (ZMod N)ˣ) : (∑ χ : DirichletCharacter ℂ N, χ⁻¹ b) =
      if b = 1 then (N.totient : ℂ) else 0 := by
    refine (Equiv.sum_comp (Equiv.inv (DirichletCharacter ℂ N)) (fun χ => χ b)).trans ?_
    simp only [sum_characters_eq,Units.val_eq_one]
  simp only [← sum_mul,hh,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,wave,Units.val_one,mul_one]
end Exact


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
