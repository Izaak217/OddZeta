module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightPeriods
public import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rational Gamma translation in both directions · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical

/-- The excluded arguments are precisely zero and the negative integers. -/
def Nonpole (x : ℚ) : Prop := ∀ n : ℕ, x ≠ -(n : ℚ)

variable {x y : ℚ}

/-- Positive arguments are not poles. -/
theorem positive_nonpole (hx : 0 < x) : Nonpole x :=
  fun n ↦ (lt_of_le_of_lt (neg_nonpos.mpr (Nat.cast_nonneg n)) hx).ne'

/-- Nonvanishing at the specified actual rational arguments. -/
theorem Nonpole.gamma_ne (hx : Nonpole x) : Complex.Gamma (x : ℂ) ≠ 0 := by
  apply Complex.Gamma_ne_zero
  intro n
  exact_mod_cast hx n

/-- A nonnegative shift is multiplication by a nonzero rational. -/
theorem Nonpole.up (hx : Nonpole x) (k : ℕ) :
    ∃ c : ℚ, c ≠ 0 ∧ Complex.Gamma ((x : ℂ) + k) = (c : ℂ) * Complex.Gamma x := by
  induction k with
  | zero => exact ⟨1,one_ne_zero,by simp⟩
  | succ k ih =>
    obtain ⟨c,hc,he⟩ := ih
    have hn : x + k ≠ 0 := by
      rw [ne_eq,add_eq_zero_iff_eq_neg]
      exact hx k
    have hn' : (x : ℂ) + k ≠ 0 := by exact_mod_cast hn
    refine ⟨(x+k)*c,mul_ne_zero hn hc,?_⟩
    rw [Nat.cast_succ,← add_assoc,Complex.Gamma_add_one _ hn',he,
      Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,mul_assoc]

/-- A shift through any integer, including negative shifts, on nonpoles. -/
theorem translate (hx : Nonpole x) (hy : Nonpole y) (k : ℤ) (he : x = y + k) :
    ∃ c : ℚ, c ≠ 0 ∧ Complex.Gamma (x : ℂ) = (c : ℂ) * Complex.Gamma y := by
  rcases le_total 0 k with h|h
  · obtain ⟨c,hc,hv⟩ := hy.up k.toNat
    have ht : (x : ℂ) = (y : ℂ) + k.toNat := by
      rw [he,Rat.cast_add,Rat.cast_intCast,← Int.cast_natCast,Int.toNat_of_nonneg h]
    exact ⟨c,hc,ht.symm ▸ hv⟩
  · obtain ⟨c,hc,hv⟩ := hx.up (-k).toNat
    have ht : (y : ℂ) = (x : ℂ) + (-k).toNat := by
      rw [he,Rat.cast_add,Rat.cast_intCast,← Int.cast_natCast,
        Int.toNat_of_nonneg (neg_nonneg.mpr h),Int.cast_neg,add_neg_cancel_right]
    refine ⟨c⁻¹,inv_ne_zero hc,?_⟩
    rw [ht,hv,Rat.cast_inv,inv_mul_cancel_left₀ (Rat.cast_ne_zero.mpr hc)]

/-- Integral nonpoles yield nonzero rational Gamma values. -/
theorem integer (hx : Nonpole x) (hd : x.den = 1) :
    ∃ c : ℚ, c ≠ 0 ∧ Complex.Gamma (x : ℂ) = (c : ℂ) := by
  have he : x = 1 + ((x.num - 1 : ℤ) : ℚ) := by
    rw [Int.cast_sub,Int.cast_one,Rat.intCast_num_of_den_eq_one hd,add_sub_cancel]
  obtain ⟨c,hc,hv⟩ := translate hx (positive_nonpole one_pos) (x.num-1) he
  rw [Rat.cast_one,Complex.Gamma_one,mul_one] at hv
  exact ⟨c,hc,hv⟩

/-- The fractional part uses the original reduced denominator. -/
theorem frac (hd : x.den ≠ 1) :
    ∃ a : Num x.den, Int.fract x = (a.val : ℚ) / x.den := by
  have hp : 0 < Int.fract x := by
    refine lt_of_le_of_ne (Int.fract_nonneg _) ?_
    intro he
    apply hd
    rw [← Rat.den_intFract x,← he,Rat.den_zero]
  have h := Rat.num_div_den (Int.fract x)
  rw [Rat.den_intFract] at h
  have hn := Rat.num_pos.mpr hp
  have hl : (Int.fract x).num < (x.den : ℤ) := by
    have hh := Int.fract_lt_one x
    rw [← h,div_lt_one (by exact_mod_cast Nat.pos_of_ne_zero x.den_ne_zero)] at hh
    exact_mod_cast hh
  refine ⟨⟨(Int.fract x).num.toNat,mem_Ico.mpr ⟨by omega,by omega⟩⟩,?_⟩
  change Int.fract x = ((Int.fract x).num.toNat : ℚ) / _
  rw [← Int.cast_natCast,Int.toNat_of_nonneg hn.le,h]

/-- A nonintegral rational Gamma period is a rational multiple of a
strictly interior period of the same denominator. -/
theorem reduce (hx : Nonpole x) (hd : x.den ≠ 1) :
    ∃ (a : Num x.den) (c : ℚ), c ≠ 0 ∧ Complex.Gamma (x : ℂ) = (c : ℂ) * gamma a := by
  obtain ⟨a,ha⟩ := frac hd
  have hy : 0 < Int.fract x := by
    rw [ha]
    exact div_pos (by exact_mod_cast pos a) (by exact_mod_cast Nat.pos_of_ne_zero x.den_ne_zero)
  obtain ⟨c,hc,hv⟩ := translate hx (positive_nonpole hy) ⌊x⌋ (Int.fract_add_floor x).symm
  rw [ha,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast] at hv
  exact ⟨a,c,hc,hv⟩

end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
