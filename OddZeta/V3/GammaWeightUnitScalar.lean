module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightUnitEuler
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Classifying the odd character lines lost at exact denominator · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Exact

open Character.Distribution Submodule


open DirichletCharacter

variable {N m : ℕ} [NeZero N] [NeZero m]

/-- Every newly introduced prime occurs only once in the imprimitive
Bernoulli coefficient, irrespective of its exponent. -/
theorem response_mul (χ : DirichletCharacter ℂ m) (h : m ∣ N)
    (d : ℕ) (hd : m*d = N) :
    responseAt (changeLevel h χ) =
      (∏ q ∈ d.primeFactors, factor χ 1 q) * responseAt χ := by
  induction d using Nat.strong_induction_on generalizing N with
  | ind d ih =>
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact NeZero.ne N (hd.symm.trans (mul_zero _))
    by_cases ho : d = 1
    · subst d
      rw [mul_one] at hd
      subst N
      rw [changeLevel_self, Nat.primeFactors_one,prod_empty,one_mul]
    obtain ⟨p,hp,k,rfl⟩ := Nat.exists_prime_and_dvd ho
    have hk : k ≠ 0 := fun he ↦ hd0 (by rw [he,mul_zero])
    let : NeZero k := ⟨hk⟩
    let : NeZero p := ⟨hp.ne_zero⟩
    have hk' : k < p*k := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (NeZero.pos k)
    have hi := ih k hk' (dvd_mul_right m k) rfl
    rw [mul_comm p k,← mul_assoc] at hd
    subst N
    rw [mul_comm p k,changeLevel_trans χ (dvd_mul_right m k) (dvd_mul_right (m*k) p),
      response_step _ hp,hi,← mul_assoc,← factors_step χ 1 hk hp]

/-- The sum over all residues equals the one over units. -/
theorem response_units (χ : DirichletCharacter ℂ m) :
    responseAt χ = ∑ u : (ZMod m)ˣ, χ u * kernel m u.val := by
  symm
  refine Fintype.sum_of_injective Units.val Units.val_injective _ _ ?_ (fun _ ↦ rfl)
  intro x hx
  rw [MulChar.map_nonunit _ (show ¬IsUnit x from fun h ↦ hx ⟨h.unit,h.unit_spec⟩),zero_mul]

/-- At the primitive conductor the coefficient is the nonzero Gauss
factor times the odd L-value at one. -/
theorem primitive_response {χ : DirichletCharacter ℂ m} (hp : χ.IsPrimitive)
    (ho : χ (-1) = -1) : responseAt χ⁻¹ = oddScalar χ := by
  have : Nontrivial (ZMod m) := ⟨⟨-1,1,sign_ne ho⟩⟩
  have h := odd_transform hp ho 1
  rw [Units.val_one,map_one,mul_one] at h
  rw [response_units,← h]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [kernel,Dist.saw,ite_eq_right u.isUnit.ne_zero,one_mul]

/-- An odd line survives when its primitive character is nontrivial
at every extra prime of the requested denominator. -/
def Survives (χ : Band N 2) : Prop :=
  ∀ p ∈ N.primeFactors \ χ.val.conductor.primeFactors,
    χ.val.primitiveCharacter (p : ZMod χ.val.conductor) ≠ 1

/-- Exact Euler product formula at an arbitrary level, with the inverse
character in the Euler factors. -/
theorem amplitude (χ : Band N 2) :
    let _ : NeZero χ.val.conductor := ⟨conductor_ne χ.val⟩
    responseAt χ.val⁻¹ =
      (∏ q ∈ N.primeFactors \ χ.val.conductor.primeFactors,
        factor χ.val.primitiveCharacter⁻¹ 1 q) * oddScalar χ.val.primitiveCharacter := by
  let : NeZero χ.val.conductor := ⟨conductor_ne χ.val⟩
  have ho : χ.val.primitiveCharacter (-1) = -1 := by
    rw [primitive_sign,χ.property]
    norm_num
  have hd := Nat.mul_div_cancel' χ.val.conductor_dvd_level
  have he := response_mul χ.val.primitiveCharacter⁻¹ χ.val.conductor_dvd_level _ hd
  rw [map_inv,changeLevel_primitiveCharacter,factors_eq _ _ _ hd,
    primitive_response χ.val.primitiveCharacter_isPrimitive ho] at he
  exact he

/-- Vanishing is exactly the missing Euler factor condition. -/
theorem response_ne (χ : Band N 2) : responseAt χ.val⁻¹ ≠ 0 ↔ Survives χ := by
  let : NeZero χ.val.conductor := ⟨conductor_ne χ.val⟩
  have ho : χ.val.primitiveCharacter (-1) = -1 := by
    rw [primitive_sign,χ.property]
    norm_num
  rw [amplitude,mul_ne_zero_iff, and_iff_left
    (oddScalar_ne χ.val.primitiveCharacter_isPrimitive ho),prod_ne_zero_iff]
  simp only [Character.Distribution.factor, Nat.sub_self,pow_zero,mul_one,MulChar.inv_apply_eq_inv',
    sub_ne_zero,ne_eq,eq_comm (a := (1 : ℂ)),inv_eq_one,Survives]

end Exact


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
