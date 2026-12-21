module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightTransfer
public import OddZeta.V3.GammaWeightRank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Every conjugate sawtooth row is an odd distribution · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Dist

open Character.Distribution


variable {N m k : ℕ} [NeZero N] [NeZero m] [NeZero k]

omit [NeZero k] in
/-- Nonzero targets have only nonzero lifts. -/
theorem lift_ne {a : ZMod m} (ha : a ≠ 0) (j : ZMod k) : lift (a,j) ≠ 0 := by
  intro h
  have ht := lift_reduce (a,j)
  rw [h,map_zero] at ht
  exact ha ht.symm

/-- Nonzero residues have nonzero images in the larger level. -/
theorem multiple_ne {a : ZMod m} (ha : a ≠ 0) (k : ℕ) [NeZero k] :
    multiple k a ≠ 0 := by
  have h : multiple k (0 : ZMod m) = 0 := by simp [multiple]
  exact h ▸ (multiple_injective k).ne ha

/-- The centered sawtooth with the exceptional value zero fixed at zero. -/
def saw (n : ℕ) (a : ZMod n) : ℂ := if a = 0 then 0 else (n : ℂ) - 2*a.val

/-- The zero class and all nonzero classes transform with the same odd sign. -/
theorem saw_odd : Function.Odd (saw N) := by
  intro a
  by_cases ha : a = 0
  · simp [ha,saw]
  have : NeZero a := ⟨ha⟩
  rw [saw,saw,ite_eq_right ha,ite_eq_right (neg_ne_zero.mpr ha),ZMod.val_neg_of_ne_zero,
    Nat.cast_sub (ZMod.val_lt _).le]
  ring

/-- Summing the residues in an affine fiber gives the centered sawtooth
at the target, with no constant term. -/
theorem saw_lifts {a : ZMod m} (ha : a ≠ 0) :
    (∑ j : ZMod k, saw (m*k) (lift (a,j))) = saw (m*k) (multiple k a) := by
  have ht := congrArg (Nat.cast : ℕ → ℂ) (sum_range_id_mul_two k)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (NeZero.pos k),Nat.cast_one,Nat.cast_two,
    Nat.cast_sum] at ht
  simp only [saw,multiple_ne ha k,lift_ne ha,ite_false,lift_val,
    multiple_val,Nat.cast_add,Nat.cast_mul]
  rw [sum_sub_distrib,sum_const,← mul_sum,sum_add_distrib,sum_const,← mul_sum,
    card_univ,ZMod.card,nsmul_eq_mul,nsmul_eq_mul,Gauss.sum_val (fun n ↦ (n : ℂ))]
  linear_combination -(m : ℂ) * ht

/-- A conjugate row on the full finite cyclic group. -/
def conjugate (u : (ZMod N)ˣ) (a : ZMod N) : ℂ := saw N (u.val*a)

/-- Every unit translate belongs to the odd distribution space. -/
theorem conjugate_mem (u : (ZMod N)ˣ) : conjugate u ∈ space N :=
  rotate (of_lifts saw (fun _ _ ↦ saw_odd) (fun _ _ _ _ _ h ↦ saw_lifts h)) u

omit [NeZero N] in
/-- Restriction to nonzero numerators is exactly the existing Gamma column. -/
theorem conjugate_num (u : (ZMod N)ˣ) (a : Num N) :
    conjugate u a.val = column a u := by
  rw [conjugate,saw,ite_eq_right (residue_ne_zero a u),column,weight,H]
  push_cast
  rfl

end Dist


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
