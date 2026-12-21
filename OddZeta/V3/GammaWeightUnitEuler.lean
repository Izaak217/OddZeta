module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightExact
public import OddZeta.V3.CharacterEuler
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The imprimitive factors in the odd Bernoulli coefficient · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Exact

open Character.Distribution Submodule


open DirichletCharacter

variable {N m k : ℕ} [NeZero N] [NeZero m] [NeZero k]

/-- Common-level Bernoulli row scaled to agree with the primitive nonzero
coefficient from the principal logarithm calculation. -/
def kernel (N : ℕ) (a : ZMod N) : ℂ := tau * Dist.saw N a / (2 * (N : ℂ))

/-- Its multiplicative coefficient with the direct character convention. -/
def responseAt (χ : DirichletCharacter ℂ m) : ℂ :=
  ∑ a : ZMod m, χ a * kernel m a

/-- The normalized coefficient of an embedded point is independent of level. -/
theorem kernel_multiple (k : ℕ) [NeZero k] (a : ZMod m) :
    kernel (m*k) (multiple k a) = kernel m a := by
  by_cases ha : a = 0
  · simp [ha,kernel,Dist.saw,multiple]
  simp only [kernel,Dist.saw,Dist.multiple_ne ha k,ha,ite_false,multiple_val,Nat.cast_mul]
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  apply (div_eq_div_iff (mul_ne_zero two_ne_zero (mul_ne_zero hm hk))
    (mul_ne_zero two_ne_zero hm)).mpr
  ring

/-- Distribution of the normalized row, including the fiber above zero. -/
theorem kernel_lifts (a : ZMod m) :
    (∑ j : ZMod k, kernel (m*k) (lift (a,j))) = kernel m a := by
  have h : Dist.saw (m*k) ∈ Dist.space (m*k) :=
    Dist.of_lifts Dist.saw (fun _ _ ↦ Dist.saw_odd)
      (fun _ _ _ _ _ h ↦ Dist.saw_lifts h)
  simp only [kernel,← sum_div,← mul_sum,Dist.sum_lifts h]
  exact kernel_multiple k a

/-- Removing all multiples of the new prime gives the weight-one factor.
The normalized zero term makes the same calculation valid at level one. -/
theorem response_step (χ : DirichletCharacter ℂ m) (hk : k.Prime) :
    responseAt (changeLevel (dvd_mul_right m k) χ) = factor χ 1 k * responseAt χ := by
  let F (a : ZMod (m*k)) :=
    χ (ZMod.castHom (dvd_mul_right m k) (ZMod m) a) * kernel (m*k) a
  have hall : ∑ a, F a = responseAt χ := by
    let e := Equiv.ofBijective _ (lift_bijective (m := m) (k := k))
    rw [← Equiv.sum_comp e,Fintype.sum_prod_type,responseAt]
    refine sum_congr rfl fun a _ ↦ ?_
    simp only [F,e,Equiv.ofBijective_apply,lift_reduce,← mul_sum,kernel_lifts]
  have hrem : ∑ a : ZMod (m*k), (if k ∣ a.val then F a else 0) =
      χ (k : ZMod m) * responseAt χ := by
    rw [responseAt,mul_sum]
    symm
    refine Fintype.sum_of_injective (multiple k) (multiple_injective k) _ _ ?_ ?_
    · intro a ha
      rw [ite_eq_right]
      rintro ⟨j,hj⟩
      have hl := ZMod.val_lt a
      rw [hj,mul_comm m k] at hl
      have h : j < m := (Nat.mul_lt_mul_left (NeZero.pos k)).mp hl
      exact ha ⟨(j : ZMod m),by rw [multiple,ZMod.val_natCast_of_lt h,← Nat.cast_mul,← hj,
        ZMod.natCast_zmod_val]⟩
    · intro a
      simp only [F,multiple_val,ite_eq_left (dvd_mul_right k _),kernel_multiple]
      rw [multiple,map_mul,map_natCast (ZMod.castHom _ _),map_natCast (ZMod.castHom _ _),
        ZMod.natCast_zmod_val,map_mul,mul_assoc]
  calc
    _ = ∑ a, F a - ∑ a : ZMod (m*k), (if k ∣ a.val then F a else 0) := by
      rw [responseAt,← sum_sub_distrib]
      refine sum_congr rfl fun a _ ↦ ?_
      have he := inflated χ hk a.val
      rw [ZMod.natCast_zmod_val] at he
      have hc : ZMod.castHom (dvd_mul_right m k) (ZMod m) a = (a.val : ZMod m) := by
        rw [← map_natCast (ZMod.castHom (dvd_mul_right m k) (ZMod m)),ZMod.natCast_zmod_val]
      dsimp only [F]
      rw [he,hc]
      split <;> simp
    _ = _ := by
      unfold Character.Distribution.factor
      rw [hall,hrem,Nat.sub_self,pow_zero,mul_one,sub_mul,one_mul]

end Exact


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
