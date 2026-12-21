module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterUnitDistribution
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Imprimitive factors for the even weight-one values · v3.0.0

The new prime factor is 1 minus a character value and can vanish.
The primitive route avoids such a loss independently for every character.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Distribution

open Finset DirichletCharacter

variable {m k N : ℕ} [NeZero m] [NeZero k] [NeZero N]

/-- Sign-projected logarithmic coefficient. -/
def logarithmic (χ : DirichletCharacter ℂ m) : ℂ :=
  ∑ a : ZMod m, χ a * projected 1 a

/-- For an even character the original complex sum is exactly this projection. -/
theorem logarithmic_eq {χ : DirichletCharacter ℂ m} (hc : χ (-1) = 1) :
    logarithmic χ⁻¹ = response χ 1 := by
  have h := parity_match (w := 1) (χ := χ) (by simpa using hc) 1
  simp only [Units.val_one, one_mul, map_one] at h
  rw [← h, logarithmic]
  symm
  refine Fintype.sum_of_injective Units.val Units.val_injective _ _ ?_ (fun _ => rfl)
  intro a ha
  rw [MulChar.map_nonunit _ (show ¬ IsUnit a from fun h => ha ⟨h.unit, h.unit_spec⟩), zero_mul]

/-- The embedded representative gives the same logarithm at the larger level. -/
theorem embedded_log (a : ZMod m) (k : ℕ) [NeZero k] :
    projected 1 (multiple k a) = projected 1 a := by
  by_cases ha : a = 0
  · simp [ha, projected, multiple]
  have hm : multiple k a ≠ 0 := by
    have h : multiple k (0 : ZMod m) = 0 := by simp [multiple]
    exact h ▸ (multiple_injective k).ne ha
  rw [projected_one hm, projected_one ha, multiple,
    ← nsmul_eq_mul k (a.val : ZMod (m*k)), AddChar.map_nsmul_eq_pow, phase_raise,
    ZMod.natCast_zmod_val]

/-- One Euler step at order one. The hypothesis excludes a zero
argument in the logarithmic distribution. -/
theorem log_step (χ : DirichletCharacter ℂ m) (hm : m ≠ 1) (hk : k.Prime) :
    logarithmic (changeLevel (dvd_mul_right m k) χ) =
      factor χ 1 k * logarithmic χ := by
  let F (a : ZMod (m*k)) :=
    χ (ZMod.castHom (dvd_mul_right m k) (ZMod m) a) * projected 1 a
  have hall : ∑ a, F a = logarithmic χ := by
    let e := Equiv.ofBijective _ (lift_bijective (m := m) (k := k))
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, logarithmic]
    apply sum_congr rfl
    intro a _
    simp only [F, e, Equiv.ofBijective_apply, lift_reduce, ← mul_sum]
    by_cases ha : a = 0
    · have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr hm
      rw [ha, χ.map_nonunit not_isUnit_zero, zero_mul, zero_mul]
    · rw [projected_sum k ha]
  have hrem : ∑ a : ZMod (m*k), (if k ∣ a.val then F a else 0) =
      χ (k : ZMod m) * logarithmic χ := by
    rw [logarithmic, mul_sum]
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
      dsimp only [F]
      rw [multiple_val, ite_eq_left (dvd_mul_right k _), embedded_log, multiple, map_mul,
        map_natCast (ZMod.castHom (dvd_mul_right m k) (ZMod m)),
        map_natCast (ZMod.castHom (dvd_mul_right m k) (ZMod m)),
        ZMod.natCast_zmod_val, map_mul, mul_assoc]
  calc
    _ = ∑ a, F a - ∑ a : ZMod (m*k), (if k ∣ a.val then F a else 0) := by
      rw [logarithmic, ← sum_sub_distrib]
      refine sum_congr rfl fun a _ => ?_
      have h := inflated χ hk a.val
      rw [ZMod.natCast_zmod_val] at h
      have hc : ZMod.castHom (dvd_mul_right m k) (ZMod m) a = (a.val : ZMod m) := by
        rw [← map_natCast (ZMod.castHom (dvd_mul_right m k) (ZMod m)), ZMod.natCast_zmod_val]
      dsimp only [F]
      rw [h, hc]
      split <;> simp
    _ = _ := by rw [hall, hrem, factor, Nat.sub_self, pow_zero, mul_one, sub_mul, one_mul]

/-- Repeated lifting at the logarithmic boundary. -/
theorem log_mul (χ : DirichletCharacter ℂ m) (hm : m ≠ 1) (h : m ∣ N)
    (d : ℕ) (hd : m*d = N) :
    logarithmic (changeLevel h χ) =
      (∏ q ∈ d.primeFactors, factor χ 1 q) * logarithmic χ := by
  induction d using Nat.strong_induction_on generalizing N with
  | ind d ih =>
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact NeZero.ne N (hd.symm.trans (mul_zero _))
    by_cases ho : d = 1
    · subst d
      rw [mul_one] at hd
      subst N
      rw [changeLevel_self, Nat.primeFactors_one, prod_empty, one_mul]
    obtain ⟨p, hp, k, rfl⟩ := Nat.exists_prime_and_dvd ho
    have hk : k ≠ 0 := fun he => hd0 (by rw [he, mul_zero])
    let : NeZero k := ⟨hk⟩
    let : NeZero p := ⟨hp.ne_zero⟩
    have hk' : k < p*k := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (NeZero.pos k)
    have hi := ih k hk' (dvd_mul_right m k) rfl
    have hmk : m*k ≠ 1 := fun he => hm (Nat.eq_one_of_dvd_one ⟨k, he.symm⟩)
    rw [mul_comm p k, ← mul_assoc] at hd
    subst N
    rw [mul_comm p k, changeLevel_trans χ (dvd_mul_right m k) (dvd_mul_right (m*k) p),
      log_step _ hmk hp, hi, ← mul_assoc, ← factors_step χ 1 hk hp]

/-- The weight-one version of the imprimitive formula for an even
primitive nonprincipal character. It requires no absolute convergence. -/
theorem logarithmic_euler (i : Index) (hi : i.j = 1) (h : i.f ∣ N) :
    response (changeLevel h i.χ) 1 = multiplier i.χ N 1 * i.value := by
  have he : i.χ (-1) = 1 := by rw [i.parity, hi, Nat.sub_self, pow_zero]
  have he' : changeLevel h i.χ (-1) = 1 := by
    have hh := changeLevel_eq_cast_of_dvd i.χ h (-1)
    rw [Units.val_neg, Units.val_one, ZMod.cast_neg h, ZMod.cast_one h, he] at hh
    exact hh
  have hid : response i.χ 1 = gauss i.χ * i.value := by
    have hh := analytic_gauss i 1
    simp only [Units.val_one, mul_one, map_one, one_mul, hi] at hh
    exact hh
  have hd := Nat.mul_div_cancel' h
  rw [← logarithmic_eq he', ← map_inv, log_mul _ (i.level_ne_one hi) h _ hd,
    factors_eq _ _ _ hd, logarithmic_eq he, hid, multiplier, Nat.sub_self, pow_zero, inv_one]
  ring

end OddZeta.V3.Character.Distribution

#lint+ docBlameThm

