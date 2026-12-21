module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightGaussFinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Odd scalar distributions on a fixed finite cyclic group · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Dist

open Character.Distribution


variable {N m k : ℕ} [NeZero N] [NeZero m] [NeZero k]

/-- Sum over the preimages of the k-th power in additive notation. -/
def transfer (k : ℕ) (f : ZMod N → ℂ) (a : ZMod N) : ℂ :=
  ∑ x, if (k : ZMod N)*x = a then f x else 0

/-- Odd distributions with every divisor relation imposed on the image
of the corresponding power map. No prime-power hypothesis occurs. -/
def space (N : ℕ) [NeZero N] : Submodule ℂ (ZMod N → ℂ) where
  carrier := {f | Function.Odd f ∧ ∀ k : ℕ, k ∣ N → ∀ x : ZMod N,
    transfer k f (k*x) = f (k*x)}
  zero_mem' := by
    exact ⟨by intro x; simp,fun k _ x ↦ by simp [transfer]⟩
  add_mem' := by
    rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    refine ⟨fun x ↦ ?_,fun k hk x ↦ ?_⟩
    · exact (congrArg₂ (· + ·) (hf x) (hg x)).trans (neg_add _ _).symm
    · rw [Pi.add_apply,← hf' k hk,← hg' k hk,transfer,transfer,transfer,← sum_add_distrib]
      refine sum_congr rfl fun _ _ ↦ ?_
      simp only [Pi.add_apply,ite_add_ite,add_zero]
  smul_mem' := by
    rintro r f ⟨hf,hf'⟩
    refine ⟨fun x ↦ ?_,fun k hk x ↦ ?_⟩
    · simp only [Pi.smul_apply,hf x,smul_neg]
    · rw [Pi.smul_apply,← hf' k hk,transfer,transfer,smul_sum]
      refine sum_congr rfl fun _ _ ↦ ?_
      simp only [Pi.smul_apply,smul_ite,smul_zero]

/-- A unit permutes each fiber, changing only its target. -/
theorem rotate {f : ZMod N → ℂ} (hf : f ∈ space N) (u : (ZMod N)ˣ) :
    (fun x ↦ f (u.val*x)) ∈ space N := by
  refine ⟨fun x ↦ by dsimp only; rw [mul_neg]; exact hf.1 _ ,fun j hj x ↦ ?_⟩
  dsimp only
  rw [mul_left_comm u.val,← hf.2 j hj]
  unfold transfer
  refine Fintype.sum_equiv u.mulLeft _ _ fun a ↦ ?_
  rw [Units.mulLeft_apply,mul_left_comm (j : ZMod N),mul_left_comm (j : ZMod N) u.val]
  simp only [u.isUnit.mul_right_inj]

omit [NeZero m] [NeZero k] in
/-- Multiplication forgets the lift index. -/
theorem mul_lift (a : ZMod m) (j : ZMod k) :
    (k : ZMod (m*k)) * lift (a,j) = multiple k a := by
  rw [lift,multiple,mul_add,← mul_assoc,mul_comm (k : ZMod (m*k)) m,
    ← Nat.cast_mul m k,ZMod.natCast_self,zero_mul,add_zero]

/-- The power-map sum is precisely the sum over the standard lifts. -/
theorem transfer_eq (f : ZMod (m*k) → ℂ) (a : ZMod m) :
    transfer k f (multiple k a) = ∑ j : ZMod k, f (lift (a,j)) := by
  let e := Equiv.ofBijective _ (lift_bijective (m := m) (k := k))
  rw [transfer,← Equiv.sum_comp e,Fintype.sum_prod_type]
  simp only [e,Equiv.ofBijective_apply,mul_lift,(multiple_injective k).eq_iff]
  rw [sum_comm]
  simp

/-- Read any divisor relation in canonical coordinates. -/
theorem sum_lifts {f : ZMod (m*k) → ℂ} (hf : f ∈ space (m*k)) (a : ZMod m) :
    (∑ j : ZMod k, f (lift (a,j))) = f (multiple k a) := by
  rw [← transfer_eq,multiple,hf.2 k (dvd_mul_left _ _)]

end Dist


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
