module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterCube
public import OddZeta.V3.CharacterFourier
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Distribution for the absolute higher-weight series · v3.0.0

This is the common-level version of the Fourier calculation. It is
independent of the primitive-conductor route used for the main family.
No distribution identity here is invoked at weight one.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Distribution

open Cube Finset

variable {m k w : ℕ} [NeZero m] [NeZero k]

/-- The same circle series indexed by the actual frequency. The zero
term vanishes under the totalized field convention. -/
theorem full_series {z : ℂ} (hz : ‖z‖ = 1) (hw : 1 < w) :
    HasSum (fun n : ℕ => z ^ n / (n : ℂ) ^ w) (period w z) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one, Nat.cast_zero, zero_pow (Nat.zero_lt_of_lt hw).ne',
    div_zero, sub_zero]
  apply (period_series hw hz).congr_fun
  intro n
  push_cast
  rw [div_eq_mul_inv, div_eq_mul_inv, one_mul]

/-- Orthogonality of all k-th roots at a fixed frequency. -/
theorem root_sum (k : ℕ) [NeZero k] (n : ℕ) :
    ∑ a : ZMod k, ZMod.stdAddChar a ^ n = if k ∣ n then (k : ℂ) else 0 := by
  simp_rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm (n : ZMod k)]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar k), ZMod.card]
  split_ifs <;> simp_all [ZMod.natCast_eq_zero_iff]

/-- The root filter acts on the full numerical series by pure
distribution, with no missing convergence factor. -/
theorem distribution (k : ℕ) [NeZero k] {z : ℂ} (hz : ‖z‖ = 1) (hw : 1 < w) :
    (k : ℂ) ^ (w-1) * ∑ a : ZMod k, period w (z * ZMod.stdAddChar a) =
      period w (z ^ k) := by
  let F := fun n : ℕ => (k : ℂ) ^ (w-1) *
    ∑ a : ZMod k, (z * ZMod.stdAddChar a) ^ n / (n : ℂ) ^ w
  have he (a : ZMod k) : ‖z * ZMod.stdAddChar a‖ = 1 := by
    rw [norm_mul, hz, one_mul]
    exact Circle.norm_coe _
  have h : HasSum F ((k : ℂ) ^ (w-1) *
      ∑ a : ZMod k, period w (z * ZMod.stdAddChar a)) :=
    (hasSum_sum (s := univ) fun a _ => full_series (he a) hw).mul_left _
  have hf (n : ℕ) : F n = (k : ℂ) ^ (w-1) *
      (z ^ n * (if k ∣ n then (k : ℂ) else 0) / (n : ℂ) ^ w) := by
    simp only [F, mul_pow, ← sum_div, ← mul_sum, root_sum]
  have hi : Function.Injective (fun n : ℕ => k * n) :=
    fun _ _ => Nat.eq_of_mul_eq_mul_left (NeZero.pos k)
  have h0 (n : ℕ) (hn : n ∉ Set.range (fun l : ℕ => k * l)) : F n = 0 := by
    have hd : ¬ k ∣ n := fun ⟨l, hl⟩ => hn ⟨l, hl.symm⟩
    rw [hf, ite_eq_right hd, mul_zero, zero_div, mul_zero]
  apply ((hi.hasSum_iff h0).mpr h).unique
  apply (full_series (show ‖z ^ k‖ = 1 by rw [norm_pow, hz, one_pow]) hw).congr_fun
  intro n
  rw [Function.comp_apply, hf, ite_eq_left (dvd_mul_right k n), Nat.cast_mul, mul_pow,
    ← pow_mul, ← mul_div_assoc, mul_left_comm _ (z ^ (k*n)), ← pow_succ,
    Nat.sub_add_cancel (Nat.zero_lt_of_lt hw), mul_comm (z ^ (k*n)),
    mul_div_mul_left _ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne k)))]

/-- Embedding a lower level angle by multiplication of its numerator. -/
theorem phase_mul (m k n : ℕ) [NeZero m] [NeZero k] :
    ZMod.stdAddChar ((m : ZMod (m*k)) * (n : ZMod (m*k))) =
      ZMod.stdAddChar (n : ZMod k) := by
  rw [← Nat.cast_mul, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply,
    ZMod.toCircle_natCast, ZMod.toCircle_natCast, Nat.cast_mul, Nat.cast_mul]
  congr 1
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [mul_left_comm, mul_div_mul_left _ _ hm]

/-- Exponentiating at the large level gives the designated low-level phase. -/
theorem phase_raise (m k n : ℕ) [NeZero m] [NeZero k] :
    ZMod.stdAddChar (n : ZMod (m*k)) ^ k = ZMod.stdAddChar (n : ZMod m) := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← Nat.cast_mul, ZMod.stdAddChar_apply,
    ZMod.stdAddChar_apply, ZMod.toCircle_natCast, ZMod.toCircle_natCast, Nat.cast_mul,
    Nat.cast_mul]
  congr 1
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  rw [mul_left_comm, mul_comm (m : ℂ), mul_div_mul_left _ _ hk]

end OddZeta.V3.Character.Distribution

#lint+ docBlameThm

