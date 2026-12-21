module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterDistribution
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # One prime step in the imprimitive Fourier coefficient · v3.0.0

All lifts are first summed without a unit restriction. Removing the
multiples of the extra prime supplies the exact Euler factor, also when
this prime already divides the old level.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Distribution

open Finset DirichletCharacter Cube

variable {m k w : ℕ} [NeZero m] [NeZero k]

/-- The canonical representatives of the k lifts over a residue modulo m. -/
def lift (u : ZMod m × ZMod k) : ZMod (m*k) :=
  u.1.val + (m : ZMod (m*k)) * u.2.val

/-- The displayed representative is in range. -/
theorem lift_val (u : ZMod m × ZMod k) :
    (lift u).val = u.1.val + m * u.2.val := by
  rw [lift, ← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast, Nat.mod_eq_of_lt]
  calc
    _ < m + m * u.2.val := Nat.add_lt_add_right (ZMod.val_lt _) _
    _ = m * (u.2.val + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (ZMod.val_lt _)

omit [NeZero k] in
/-- Reduction forgets exactly the second coordinate. -/
theorem lift_reduce (u : ZMod m × ZMod k) :
    ZMod.castHom (dvd_mul_right m k) (ZMod m) (lift u) = u.1 := by
  rw [lift, map_add, map_mul, map_natCast, map_natCast, ZMod.natCast_zmod_val,
    ZMod.natCast_self, zero_mul, add_zero]

/-- The list counts each lift once, even at repeated prime factors. -/
theorem lift_bijective : Function.Bijective (lift (m := m) (k := k)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card]⟩
  intro u v huv
  have he : u.1 = v.1 := by rw [← lift_reduce u, huv, lift_reduce]
  have h := congrArg ZMod.val huv
  rw [lift_val, lift_val, he, Nat.add_left_cancel_iff] at h
  exact Prod.ext he (ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (NeZero.pos m) h))

/-- A Fourier coefficient over all residues. The nonunits contribute zero. -/
def total (χ : DirichletCharacter ℂ m) (w : ℕ) : ℂ :=
  ∑ a : ZMod m, χ a * period w (ZMod.stdAddChar a)

/-- The sum before removing the new nonunits. -/
def all (χ : DirichletCharacter ℂ m) (k w : ℕ) [NeZero k] : ℂ :=
  ∑ a : ZMod (m*k), χ (ZMod.castHom (dvd_mul_right m k) (ZMod m) a) *
    period w (ZMod.stdAddChar a)

/-- Summing all lifts supplies the distribution factor only. -/
theorem all_eq (χ : DirichletCharacter ℂ m) (k : ℕ) [NeZero k] (hw : 1 < w) :
    (k : ℂ) ^ (w-1) * all χ k w = total χ w := by
  let e := Equiv.ofBijective _ (lift_bijective (m := m) (k := k))
  unfold all total
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro a _
  have hh (b : ZMod k) : ZMod.stdAddChar (lift (a, b)) =
      ZMod.stdAddChar (a.val : ZMod (m*k)) * ZMod.stdAddChar b := by
    rw [lift, AddChar.map_add_eq_mul, phase_mul, ZMod.natCast_zmod_val]
  simp only [e, Equiv.ofBijective_apply, lift_reduce, hh, ← mul_sum]
  rw [mul_left_comm, distribution k (z := ZMod.stdAddChar (a.val : ZMod (m*k))) (Circle.norm_coe _) hw, phase_raise, ZMod.natCast_zmod_val]

omit [NeZero m] [NeZero k] in
/-- The inflated character differs from the pullback precisely at the
extra multiples of the new prime. -/
theorem inflated (χ : DirichletCharacter ℂ m) (hk : k.Prime) (n : ℕ) :
    changeLevel (dvd_mul_right m k) χ (n : ZMod (m*k)) =
      if k ∣ n then 0 else χ (n : ZMod m) := by
  have hu : IsUnit (n : ZMod (m*k)) ↔ n.Coprime m ∧ ¬ k ∣ n := by
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_mul_iff_right, show n.Coprime k ↔ k.Coprime n from Nat.coprime_comm,
      hk.coprime_iff_not_dvd]
  split
  next h => exact MulChar.map_nonunit _ (fun u => (hu.mp u).2 h)
  next h =>
    by_cases hc : n.Coprime m
    · have hv := hu.mpr ⟨hc, h⟩
      rw [← hv.unit_spec, changeLevel_eq_cast_of_dvd, hv.unit_spec,
        ZMod.cast_natCast (dvd_mul_right m k)]
    · rw [MulChar.map_nonunit _ (fun u => hc (hu.mp u).1),
        MulChar.map_nonunit _ (fun u => hc ((ZMod.isUnit_iff_coprime n m).mp u))]

/-- The removed multiples, with canonical representatives. -/
def multiple (k : ℕ) (a : ZMod m) : ZMod (m*k) := (k : ZMod (m*k)) * a.val

/-- Their values in the large level. -/
theorem multiple_val (k : ℕ) [NeZero k] (a : ZMod m) : (multiple k a).val = k * a.val := by
  rw [multiple, ← Nat.cast_mul, ZMod.val_natCast, Nat.mod_eq_of_lt]
  rw [mul_comm m k]
  exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt a) (NeZero.pos k)

/-- They form a one-to-one copy of the original level. -/
theorem multiple_injective (k : ℕ) [NeZero k] :
    Function.Injective (multiple (m := m) k) := by
  intro a b h
  have e := congrArg ZMod.val h
  rw [multiple_val, multiple_val] at e
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (NeZero.pos k) e)

/-- The sum of the terms excluded when inflating to a new prime. -/
def removed (χ : DirichletCharacter ℂ m) (k w : ℕ) [NeZero k] : ℂ :=
  ∑ a : ZMod (m*k), if k ∣ a.val then
    χ (ZMod.castHom (dvd_mul_right m k) (ZMod m) a) * period w (ZMod.stdAddChar a) else 0

/-- At the excluded multiples, the phases run through the original
level and the character contributes a common extra value. -/
theorem removed_eq (χ : DirichletCharacter ℂ m) (k w : ℕ) [NeZero k] :
    removed χ k w = χ (k : ZMod m) * total χ w := by
  rw [removed, total, mul_sum]
  symm
  refine Fintype.sum_of_injective (multiple k) (multiple_injective k) _ _ ?_ ?_
  · intro a ha
    rw [ite_eq_right]
    rintro ⟨l, hl⟩
    have hh := ZMod.val_lt a
    rw [hl, mul_comm m k] at hh
    have h : l < m := (Nat.mul_lt_mul_left (NeZero.pos k)).mp hh
    apply ha
    refine ⟨(l : ZMod m), ?_⟩
    rw [multiple, ZMod.val_natCast, Nat.mod_eq_of_lt h, ← Nat.cast_mul, ← hl,
      ZMod.natCast_zmod_val]
  · intro a
    rw [multiple_val, ite_eq_left (dvd_mul_right k _), multiple, map_mul,
      map_natCast (ZMod.castHom (dvd_mul_right m k) (ZMod m)),
      map_natCast (ZMod.castHom (dvd_mul_right m k) (ZMod m)),
      ZMod.natCast_zmod_val, map_mul, ← nsmul_eq_mul k (a.val : ZMod (m*k)),
      AddChar.map_nsmul_eq_pow, phase_raise, ZMod.natCast_zmod_val, mul_assoc]

/-- Subtract the excluded terms from the sum over all lifts. -/
theorem total_eq (χ : DirichletCharacter ℂ m) (hk : k.Prime) (w : ℕ) :
    total (changeLevel (dvd_mul_right m k) χ) w = all χ k w - removed χ k w := by
  rw [total, all, removed, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  have h := inflated χ hk a.val
  rw [ZMod.natCast_zmod_val] at h
  have hc : ZMod.castHom (dvd_mul_right m k) (ZMod m) a = (a.val : ZMod m) := by
    rw [← map_natCast (ZMod.castHom (dvd_mul_right m k) (ZMod m)), ZMod.natCast_zmod_val]
  rw [h, hc]
  split <;> simp

/-- The one-prime Euler factor, with the distribution factor cleared. -/
theorem prime_step (χ : DirichletCharacter ℂ m) (hk : k.Prime) (hw : 1 < w) :
    (k : ℂ) ^ (w-1) * total (changeLevel (dvd_mul_right m k) χ) w =
      (1 - χ (k : ZMod m) * (k : ℂ) ^ (w-1)) * total χ w := by
  rw [total_eq χ hk, mul_sub, all_eq χ k hw, removed_eq]
  ring

end OddZeta.V3.Character.Distribution

#lint+ docBlameThm

