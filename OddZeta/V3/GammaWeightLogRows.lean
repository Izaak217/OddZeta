module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightSaw
public import OddZeta.V3.GammaWeightLogarithms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The normalized Gamma logarithms satisfy the full distribution law · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Dist

open Character.Distribution


variable {N m k : ℕ} [NeZero N] [NeZero m] [NeZero k]

/-- After Tate normalization the only remaining correction to Gauss
multiplication is a known multiple of the logarithm of the fiber size. -/
theorem centered_sum {s : ℝ} (hs : 0 < s) :
    (∑ j : ZMod k, centeredLog ((s+j.val)/k)) =
      centeredLog s + (1 - 2*s) * Real.log k := by
  simp only [centeredLog,sum_sub_distrib,← mul_sum,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
  rw [← Gauss.fiber_eq,Gauss.log_formula hs]
  ring

variable (L : ℝ →ₗ[ℚ] ℂ) (hL : logs ≤ LinearMap.ker L)

/-- Read the normalized logarithm modulo algebraic logarithms. Zero at
the origin is a convention for the distribution, not a Gamma value. -/
def period (n : ℕ) (x : ZMod n) : ℂ :=
  if x = 0 then 0 else L (centeredLog ((x.val : ℝ)/n))

include hL in
/-- Euler reflection makes the resulting function odd. -/
theorem period_odd : Function.Odd (period L N) := by
  intro x
  by_cases hx : x = 0
  · simp [hx,period]
  have : NeZero x := ⟨hx⟩
  have hn := NeZero.pos N
  let a : Num N := ⟨x.val,mem_Ico.mpr
    ⟨Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr hx),ZMod.val_lt x⟩⟩
  have h := LinearMap.mem_ker.mp (hL (reflection a))
  rw [map_add] at h
  rw [period,period,ite_eq_right hx,ite_eq_right (neg_ne_zero.mpr hx),
    ZMod.val_neg_of_ne_zero,Nat.cast_sub (ZMod.val_lt _).le,sub_div,
    div_self (Nat.cast_ne_zero.mpr hn.ne'),eq_neg_iff_add_eq_zero,add_comm]
  exact h

include hL in
/-- Gauss multiplication gives every divisor relation, because the
affine exponent of k is rational at every sampled point. -/
theorem period_lifts {a : ZMod m} (ha : a ≠ 0) :
    (∑ j : ZMod k, period L (m*k) (lift (a,j))) = period L (m*k) (multiple k a) := by
  have hm := NeZero.pos m
  have hk := NeZero.pos k
  have hp := Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr ha)
  have hs : 0 < (a.val : ℝ)/m := by positivity
  have he (j : ZMod k) : ((a.val : ℝ)+(m:ℝ)*j.val)/(m*(k:ℝ)) = ((a.val:ℝ)/m+j.val)/k := by
    field_simp
  have hz : (1 - 2*((a.val : ℝ)/m))*Real.log k ∈ logs := by
    have h := logs.smul_mem (1 - 2*((a.val : ℚ)/m)) (log_nat hk)
    simpa only [Rat.smul_def,Rat.cast_sub,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat,
      Rat.cast_div,Rat.cast_natCast] using h
  simp only [period,multiple_ne ha k,lift_ne ha,ite_false,lift_val,multiple_val,
    Nat.cast_add,Nat.cast_mul,he]
  rw [← map_sum,centered_sum hs,map_add,LinearMap.mem_ker.mp (hL hz),add_zero,
    mul_comm (m : ℝ),mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hk.ne')]

include hL in
/-- All conjugation and divisor constraints hold simultaneously. -/
theorem period_mem : period L N ∈ space N :=
  of_lifts (period L) (fun _ _ ↦ period_odd L hL) (fun _ _ _ _ _ h ↦ period_lifts L hL h)

omit [NeZero N] in
/-- At a nonzero numerator the raw period has no endpoint correction. -/
theorem period_num (a : Num N) :
    period L N a.val = L (centeredLog ((a.val : ℝ)/N)) := by
  have hn : (a.val : ZMod N) ≠ 0 :=
    (ZMod.val_ne_zero _).mp (by rw [ZMod.val_natCast_of_lt (lt a)]; exact (pos a).ne')
  rw [period,ite_eq_right hn,ZMod.val_natCast_of_lt (lt a)]

end Dist


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
