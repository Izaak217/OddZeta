module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The Hodge weights telescope through all numerators · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical

variable {N : ℕ}

/-- The cut on the subinterval of numerators is precisely the shorter interval. -/
theorem cut (a : Num N) : (Ico 1 N).filter (· < a.val) = Ico 1 a.val := by
  ext j
  have := lt a
  simp only [mem_filter,mem_Ico]
  omega

/-- A unit cannot send a strictly interior numerator to the zero class.
The numerator need not be prime to the level. -/
theorem residue_ne_zero (a : Num N) (u : (ZMod N)ˣ) :
    (u : ZMod N) * a.val ≠ 0 := by
  intro he
  have ht : (a.val : ZMod N) = 0 := by
    apply u.isUnit.mul_left_cancel
    rw [mul_zero,he]
  have hh := (ZMod.val_eq_zero _).mpr ht
  rw [ZMod.val_natCast_of_lt (lt a)] at hh
  exact (pos a).ne' hh

variable [NeZero N]

/-- The terminal beta slot is the only one where the two residues sum to N. -/
theorem equality_iff (j : Num N) (u : (ZMod N)ˣ) :
    (u : ZMod N).val + ((u : ZMod N) * j.val).val = N ↔ j.val + 1 = N := by
  let x : ZMod N := u
  have he : x + x * j.val = x * ((j.val + 1 : ℕ) : ZMod N) := by
    rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm]
  constructor
  · intro hh
    by_contra h
    have hj := lt j
    have hz := residue_ne_zero (N := N)
      ⟨j.val+1,mem_Ico.mpr ⟨by omega,by omega⟩⟩ u
    apply hz
    change x * ((j.val+1 : ℕ) : ZMod N) = 0
    rw [← he,← ZMod.val_eq_zero,ZMod.val_add]
    change x.val + (x * j.val).val = N at hh
    rw [hh,Nat.mod_self]
  · intro hj
    rw [hj,ZMod.natCast_self,mul_zero] at he
    have hx : x * j.val ≠ 0 := residue_ne_zero j u
    have ha := (ZMod.val_ne_zero _).mpr hx
    change x.val + (x * j.val).val = N
    rcases lt_or_ge (x.val + (x * j.val).val) N with h|h
    · have ht := ZMod.val_add_of_lt h
      rw [he,ZMod.val_zero] at ht
      omega
    · have ht := ZMod.val_add_val_of_le h
      rw [he,ZMod.val_zero,zero_add] at ht
      exact ht

/-- The terminal Hodge weight is always the Tate weight. -/
theorem b_last (hN : 2 ≤ N) (u : (ZMod N)ˣ) : b (last hN) u = 1 := by
  rw [b,ite_eq_left ((equality_iff _ _).mpr (show N-1+1 = N by omega)).le]

/-- Natural-index form of the Hodge indicator. -/
def step (u : (ZMod N)ˣ) (j : ℕ) : ℤ :=
  if (u : ZMod N).val + ((u : ZMod N) * j).val ≤ N then 1 else 0

/-- A nonterminal step contributes one precisely when there is no carry. -/
theorem recurrence (u : (ZMod N)ˣ) {j : ℕ} (hj : 0 < j) (hlt : j+1 < N) :
    (N : ℤ) * step u j =
      (((u : ZMod N) * ((j+1 : ℕ) : ZMod N)).val : ℤ) -
      (((u : ZMod N) * j).val : ℤ) + N - (u : ZMod N).val := by
  have hs := (equality_iff (N := N)
    ⟨j,mem_Ico.mpr ⟨hj,by omega⟩⟩ u).not.mpr hlt.ne
  change (u : ZMod N).val + ((u : ZMod N) * j).val ≠ N at hs
  rw [step, Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm ((u : ZMod N) * j)]
  split_ifs with h
  · rw [ZMod.val_add_of_lt (lt_of_le_of_ne h hs),mul_one]
    omega
  · rw [ZMod.val_add_of_le (le_of_not_ge h),mul_zero]
    omega

/-- Telescoping through an arbitrary initial interval does not require
the terminal numerator to be coprime to the level. -/
theorem sum_steps (u : (ZMod N)ˣ) {k : ℕ} (hk : 0 < k) (hl : k < N) :
    (N : ℤ) * ∑ j ∈ Ico 1 k, step u j =
      (k : ℤ) * ((N : ℤ) - (u : ZMod N).val) - N + (((u : ZMod N) * k).val : ℤ) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Ico_self,sum_empty,Nat.cast_one,Nat.cast_one,mul_one]
    ring
  | succ k hk ih =>
    rw [sum_Ico_succ_top hk,mul_add,ih (by omega),recurrence u hk hl]
    push_cast
    ring

/-- The total number of Hodge incidences, counting the endpoint once. -/
theorem sum_b (hN : 2 ≤ N) (u : (ZMod N)ˣ) :
    ∑ j : Num N, b j u = (N : ℤ) - (u : ZMod N).val := by
  have hn : (N : ℤ) ≠ 0 := by omega
  have he := (equality_iff (last hN) u).mpr (show N - 1 + 1 = N by omega)
  change (u : ZMod N).val + ((u : ZMod N) * (N-1 : ℕ)).val = N at he
  have hs : step u (N-1) = 1 := b_last hN u
  change ∑ j : Num N, step u j.val = _
  rw [sum_coe_sort,show Ico 1 N = Ico 1 ((N-1)+1) by rw [Nat.sub_add_cancel (by omega)],
    sum_Ico_succ_top (by omega),hs]
  apply mul_left_cancel₀ hn
  rw [mul_add,sum_steps u (by omega) (by omega)]
  rw [Nat.cast_sub (by omega),Nat.cast_one]
  have he' : ((u : ZMod N).val : ℤ) + ((u : ZMod N) * (N-1 : ℕ)).val = N := by
    exact_mod_cast he
  linarith

omit [NeZero N] in
/-- The split into the initial and full intervals uses the same
exponents as the numerical beta monomial. -/
theorem sum_exponent (a : Num N) (u : (ZMod N)ˣ) :
    ∑ j : Num N, exponent a j * b j u =
      2 * (a.val : ℤ) * (∑ j : Num N, b j u) -
      2 * (N : ℤ) * (∑ j ∈ Ico 1 a.val,step u j) := by
  simp_rw [exponent,sub_mul]
  rw [sum_sub_distrib,← mul_sum]
  congr 1
  change ∑ j : Num N, (if j.val < a.val then 2 * (N : ℤ) else 0) * step u j.val = _
  rw [sum_coe_sort (Ico 1 N) (fun j ↦ (if j < a.val then 2 * (N : ℤ) else 0) * step u j)]
  simp_rw [ite_mul,zero_mul]
  rw [← sum_filter,cut,← mul_sum]

/-- The weight of the normalized Gamma period is exactly the odd sawtooth
column. At every conjugate embedding it uses the same Laurent exponents. -/
theorem H_eq (a : Num N) (u : (ZMod N)ˣ) :
    H a u = (∑ j : Num N, exponent a j * b j u) - N := by
  have hN := Nat.succ_le_of_lt (lt_of_le_of_lt (pos a) (lt a))
  rw [H,sum_exponent,sum_b hN, mul_assoc 2 (N : ℤ),sum_steps u (pos a) (lt a)]
  ring

end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
