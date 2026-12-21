module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveStrip
public import OddZeta.V3.LerchPrimitiveFloor
public import OddZeta.V3.LerchPrimitiveSplitList
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Full primitive factors and nontriviality after conductor deletion · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {m n A B u d : ℕ} {q : Nat.Primes}

/-- The full primitive integer automatically meets the quarter estimate
and contains every rational primitive prime power. -/
theorem full_factor (q : Nat.Primes) (hm : 0 < m) :
    FullFactor q m (strip m (cyclo q m)) := by
  refine ⟨?_,fun _ h => strip_saturated hm h⟩
  have h := Nat.mul_le_mul_left 4 (strip_bound hm (cyclo q m))
  rw [← mul_assoc] at h
  exact (cyclo_four q hm).trans_le h

/-- A full factor passing the lower bound and the saturation test
cannot be one. Conductor six is not an admissible index. -/
theorem FullFactor.nontrivial (h : FullFactor q m n) (hm : 3 ≤ m) (ha : Odd m ∨ 4 ∣ m) :
    1 < n := by
  by_contra! hn
  have h₀ : 0 < n := by
    by_contra! hn'
    have hz : n = 0 := by omega
    have hu := h.1
    rw [hz,mul_zero,zero_mul] at hu
    omega
  have ht := full_trial q.property hm ha (h.1.trans_le (by nlinarith [Nat.mul_le_mul_right m hn]))
  have hd := h.2 _ ht.1
  exact (not_le_of_gt ht.1.1) ((Nat.le_of_dvd h₀ hd).trans hn)

/-- Both possible branches of the split lower estimate likewise give
genuine nontrivial factors, even at the smallest odd conductors. -/
theorem SplitFactor.nontrivial (h : SplitFactor q m n) (hm : 3 ≤ m) : 1 < n := by
  by_contra! hn
  have hs : Short q.val m n := ⟨by omega,fun _ => by omega⟩
  obtain ⟨hp,hu⟩ := split_range hm h hs
  obtain ⟨_, _, ⟨_, hf⟩ | ⟨hp', _⟩⟩ := h
  · have h₀ : n = 0 ∨ n = 1 := by omega
    rcases hu with rfl | rfl <;> rcases h₀ with rfl | rfl <;> revert hf <;> decide +kernel
  · omega

/-- A complete admissible orbit supplies the required divisor unconditionally. -/
theorem full_divisor (q : Nat.Primes) (hm : 3 ≤ m) (ha : Odd m ∨ 4 ∣ m) :
    Divisor q m (strip m (cyclo q m)) :=
  strip_divisor (by omega) ha dvd_rfl ((full_factor q (by omega : 0 < m)).nontrivial hm ha)

/-- The original rational prime never divides a cyclotomic value. -/
theorem base_avoids (q : Nat.Primes) (hm : 0 < m) : ¬q.val ∣ cyclo q m := by
  intro h
  have ht := h.trans (cyclo_dvd q hm)
  have hd := Nat.dvd_sub (dvd_pow_self q.val hm.ne') ht
  rw [Nat.sub_sub_self (one_le_pow₀ q.property.pos)] at hd
  exact q.property.ne_one (Nat.eq_one_of_dvd_one hd)

/-- The deleted order factor is prime to the base, recovering its
entire gain in the split lower bound. -/
theorem split_strip (hm : 0 < m) (hd : q.val ∣ m) (ha : A ∣ cyclo q m) :
    q.val * A ≤ strip m A * m := by
  have hc : q.val.Coprime (A.gcd m) := q.property.coprime_iff_not_dvd.mpr
    (fun h => base_avoids q hm ((h.trans (Nat.gcd_dvd_left _ _)).trans ha))
  have h := Nat.le_of_dvd hm (hc.mul_dvd_of_dvd_of_dvd hd (Nat.gcd_dvd_right _ _))
  calc
    _ = strip m A * (q.val * A.gcd m) := by rw [mul_left_comm,strip_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ h

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
