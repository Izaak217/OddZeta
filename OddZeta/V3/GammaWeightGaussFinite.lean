module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightGauss
public import OddZeta.V3.CharacterInflation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Refining a Gauss fiber and its logarithmic constant · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Gauss

open Real Set

open Character.Distribution

variable {m k : ℕ} [NeZero m] [NeZero k]

/-- Canonical residues enumerate the whole integer interval. -/
theorem sum_val {A : Type} [AddCommMonoid A] (f : ℕ → A) :
    (∑ j : ZMod k, f j.val) = ∑ j ∈ Finset.range k, f j := by
  refine sum_bij (fun j _ ↦ j.val) (fun _ _ ↦ mem_range.mpr (ZMod.val_lt _))
    (fun _ _ _ _ h ↦ ZMod.val_injective _ h) ?_ (fun _ _ ↦ rfl)
  exact fun j hj ↦ ⟨j,mem_univ _,ZMod.val_natCast_of_lt (mem_range.mp hj)⟩

/-- Enumerate the fiber by residue classes. -/
theorem fiber_eq (s : ℝ) :
    fiber k s = ∑ j : ZMod k, log (Gamma ((s+j.val)/k)) :=
  (sum_val (fun j ↦ log (Gamma ((s+j)/k)))).symm

/-- Refinement by successive moduli is the full affine fiber. -/
theorem refine_fiber (s : ℝ) :
    fiber (m*k) s = ∑ a : ZMod m, fiber k ((s+a.val)/m) := by
  let e := Equiv.ofBijective _ (lift_bijective (m := m) (k := k))
  rw [fiber_eq,← Equiv.sum_comp e,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [fiber_eq]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [e,Equiv.ofBijective_apply,lift_val,Nat.cast_mul,Nat.cast_add]
  have hm := NeZero.pos m
  have hk := NeZero.pos k
  congr 2
  field_simp
  ring

/-- The affine correction at one, summed over all residue classes. -/
theorem sum_correction :
    (∑ a : ZMod m, (1 - (1 + (a.val : ℝ))/m)) = ((m : ℝ)-1)/2 := by
  have hm := NeZero.pos m
  have ht := congrArg (Nat.cast : ℕ → ℝ) (sum_range_id_mul_two m)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hm,Nat.cast_one,Nat.cast_two,Nat.cast_sum] at ht
  rw [sum_sub_distrib,← sum_div,sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,
    sum_val (fun n ↦ (n : ℝ))]
  field_simp
  linarith

/-- The constant in the multiplication formula obeys an exact cocycle
identity, valid whether or not the two moduli are coprime. -/
theorem refinement :
    fiber (m*k) 1 = fiber m 1 + m * fiber k 1 + ((m : ℝ)-1)/2 * log k := by
  rw [refine_fiber,fiber_eq (k := m)]
  have hp (a : ZMod m) : 0 < (1 + (a.val : ℝ))/m := by
    have := NeZero.pos m
    positivity
  simp_rw [fun a : ZMod m ↦ multiplication (NeZero.pos k) (hp a)]
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,sum_correction,sum_const,
    card_univ,ZMod.card,nsmul_eq_mul]

end Gauss


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
