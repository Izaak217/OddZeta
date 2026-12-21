module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingAdic
public import OddZeta.V3.CharacterUnitDistribution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From a normalized valuation to the local faithful-character test · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open ZMod

variable {p e c : ℕ} [NeZero e] {z : ℂ}

/-- The standard additive character is never zero. -/
theorem phase_nonzero (j : ZMod e) : stdAddChar j ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [phase_norm]; exact one_ne_zero)

/-- Only the identity phase is one. -/
theorem phase_ne_one {j : ZMod e} (hj : j ≠ 0) : stdAddChar j ≠ 1 := by
  rw [← AddChar.map_zero_eq_one (stdAddChar (N := e))]
  exact injective_stdAddChar.ne hj

/-- Multiplication by any of the phases preserves the exclusion of the point one. -/
theorem rotate_ne_one (hn : z ^ e ≠ 1) (j : ZMod e) : z * stdAddChar j ≠ 1 := by
  intro h
  have ht := congrArg (fun y : ℂ => y ^ e) h
  rw [mul_pow, phase_pow_period, mul_one, one_pow] at ht
  exact hn ht

namespace Adic

variable (D : Adic p)

/-- The derivative product in additive coordinates includes all and only the
nonidentity rotations. -/
theorem derivative_sum (e : ℕ) [NeZero e] :
    (∑ j ∈ univ.erase (0 : ZMod e), D.v (1 - stdAddChar j)) = e.factorization p := by
  cases e with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [← D.derivative (Character.Distribution.phase_one (n + 1))]
    symm
    apply sum_bij (fun j _ => ((j + 1 : ℕ) : ZMod (n + 1)))
    · intro j hj
      have h := Nat.succ_lt_succ (mem_range.mp hj)
      rw [mem_erase, Ne, natCast_eq_zero_iff]
      exact ⟨Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) h, mem_univ _⟩
    · intro i hi j hj h
      have he := congrArg ZMod.val h
      rw [val_natCast, val_natCast, Nat.mod_eq_of_lt (Nat.succ_lt_succ (mem_range.mp hi)),
        Nat.mod_eq_of_lt (Nat.succ_lt_succ (mem_range.mp hj))] at he
      exact Nat.succ.inj he
    · intro j hj
      have hn := (mem_erase.mp hj).1
      have h0 : j.val ≠ 0 := fun h => hn (by rw [← natCast_zmod_val j, h, Nat.cast_zero])
      have h := j.val_lt
      refine ⟨j.val - 1, mem_range.mpr (by omega), ?_⟩
      rw [Nat.sub_add_cancel (by omega), natCast_zmod_val]
    · intro j _
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]

/-- The valuation of the product over the complete rotation orbit. -/
theorem total_sum (hz : z ≠ 0) (hn : z ^ e ≠ 1) :
    (∑ j : ZMod e, D.v (1 - z * stdAddChar j)) = D.v (1 - z ^ e) := by
  rw [← D.prod _ (fun j : ZMod e => 1 - z * stdAddChar j)
    (fun j _ => sub_ne_zero.mpr (rotate_ne_one hn j).symm),
    Character.Distribution.complement_prod e hz]

/-- Assemble all local inequalities by applying the original valuation to
the complementary factors and to root differences. -/
def values (hz : z ≠ 0) (hu : D.v z = 0) (hn : z ^ e ≠ 1)
    (hc : D.v (1 - z ^ e) = c) : LocalValues e c (e.factorization p) where
  f j := D.v (1 - z * stdAddChar j)
  u j := D.v (1 - stdAddChar j)
  total := (D.total_sum hz hn).trans hc
  derivative := D.derivative_sum e
  small j hj := D.small (NeZero.pos _) (phase_pow_period j) (phase_ne_one hj)
  distance i j hj := by
    rw [AddChar.map_add_eq_mul, ← mul_assoc]
    exact (D.triangle (mul_ne_zero hz (phase_nonzero i))
      (by rw [D.mul hz (phase_nonzero i), hu, D.root (NeZero.pos _) (phase_pow_period i), add_zero])
      (rotate_ne_one hn i) (phase_ne_one hj)
      (by rw [mul_assoc, ← AddChar.map_add_eq_mul]; exact rotate_ne_one hn _)).1
  triangle i j hj := by
    rw [AddChar.map_add_eq_mul, ← mul_assoc]
    exact (D.triangle (mul_ne_zero hz (phase_nonzero i))
      (by rw [D.mul hz (phase_nonzero i), hu, D.root (NeZero.pos _) (phase_pow_period i), add_zero])
      (rotate_ne_one hn i) (phase_ne_one hj)
      (by rw [mul_assoc, ← AddChar.map_add_eq_mul]; exact rotate_ne_one hn _)).2

end Adic


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
