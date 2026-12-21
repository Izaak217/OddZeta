module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingCollapse
public import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact denominator of the character selected by a rational shift · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open ZMod

variable {N : ℕ} [NeZero N]

/-- Integer cancellation at the reduced denominator, with h = N allowed. -/
theorem reduced_dvd (h k : ℕ) : ((h : ℚ) / N).den ∣ k ↔ N ∣ k * h := by
  let a : ℚ := (h : ℚ) / N
  have hd := a.den_pos
  have hn := NeZero.pos N
  have hq : (a.num : ℚ) / a.den = (h : ℚ) / N := Rat.num_div_den a
  have he : a.num * (N : ℤ) = (h : ℤ) * a.den := by
    exact_mod_cast (div_eq_div_iff (by positivity) (by positivity)).mp hq
  have hu := congrArg Int.natAbs he
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at hu
  change a.den ∣ k ↔ _
  have ht : a.den ∣ k ↔ a.den ∣ k * a.num.natAbs :=
    ⟨fun hk => dvd_mul_of_dvd_left hk _, fun hk => a.reduced.symm.dvd_of_dvd_mul_right hk⟩
  rw [ht, ← Nat.mul_dvd_mul_iff_right hn, mul_assoc k, hu, ← mul_assoc k,
    mul_comm a.den N, Nat.mul_dvd_mul_iff_right hd]

/-- The character selected by the Fourier row of shift h/N has order exactly
the reduced denominator. -/
theorem frequency_den (N : ℕ) [NeZero N] (h : ℕ) :
    frequencyOrder (h : ZMod N) = ((h : ℚ) / N).den := by
  have he (k : ℕ) : frequencyOrder (h : ZMod N) ∣ k ↔ ((h : ℚ) / N).den ∣ k := by
    rw [frequencyOrder, orderOf_dvd_iff_pow_eq_one, ← AddChar.map_nsmul_eq_pow,
      nsmul_eq_mul, ← Nat.cast_mul, ← AddChar.map_zero_eq_one (stdAddChar (N := N)),
      injective_stdAddChar.eq_iff, natCast_eq_zero_iff, reduced_dvd]
  exact Nat.dvd_antisymm ((he _).mpr dvd_rfl) ((he _).mp dvd_rfl)

/-- Any two active shifts from the half-open interval (0,1] have different
characters unless the shifts coincide. -/
theorem shift_character_injective {h k : ℕ} (hh : 0 < h) (hk : 0 < k)
    (hhN : h ≤ N) (hkN : k ≤ N)
    (he : stdAddChar (h : ZMod N) = stdAddChar (k : ZMod N)) : h = k := by
  have hx := injective_stdAddChar he
  have hu : ((h - 1 : ℕ) : ZMod N) = ((k - 1 : ℕ) : ZMod N) := by
    rw [Nat.cast_sub hh, Nat.cast_sub hk, hx]
  have ht := congrArg ZMod.val hu
  rw [val_natCast, val_natCast, Nat.mod_eq_of_lt (by omega : h - 1 < N),
    Nat.mod_eq_of_lt (by omega : k - 1 < N)] at ht
  omega


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
