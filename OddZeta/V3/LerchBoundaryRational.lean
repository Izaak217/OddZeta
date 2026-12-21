module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchArithmetic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The rational and quadratic lines at conductor one · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset


namespace Boundary

variable {V P : Type} [AddCommGroup V] [Module ℂ V] (D : Places V P)

/-- The normalized prime valuation on ordinary positive integers is the usual
exponent in the natural factorization. -/
theorem gauge_nat (q : Nat.Primes) {n : ℕ} (hn : n ≠ 0) :
    D.gauge q (D.v (n : ℂ)) = n.factorization q.val := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n = 1
    · rw [h1, Nat.cast_one, IsBracket.one D.bracket, map_zero]
      simp
    obtain ⟨p, hp, a, ha⟩ := Nat.exists_prime_and_dvd h1
    have h0 : a ≠ 0 := by rintro rfl; simp [ha] at hn
    have hlt : a < n := by rw [ha]; exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero h0) hp.one_lt
    rw [ha, Nat.cast_mul, D.bracket (natCast_mem _ _) (natCast_mem _ _)
      (Nat.cast_ne_zero.mpr hp.ne_zero) (Nat.cast_ne_zero.mpr h0), map_add, ih a hlt h0,
      D.gauge_prime q ⟨p, hp⟩, Nat.factorization_mul hp.ne_zero h0, hp.factorization,
      Finsupp.add_apply, Nat.cast_add, Finsupp.single_apply]
    by_cases he : p = q.val
    · rw [ite_eq_left he, ite_eq_left (show q = ⟨p, hp⟩ from Subtype.ext he.symm), Nat.cast_one]
    · rw [ite_eq_right he, ite_eq_right (fun h : q = ⟨p, hp⟩ => he (congrArg Subtype.val h.symm)), Nat.cast_zero]

/-- The rational class p - 1 survives removal of p for all odd primes. -/
theorem rational_ne (q : Nat.Primes) (hq : q.val ≠ 2) :
    D.removePrime q (D.v ((q.val - 1 : ℕ) : ℂ)) ≠ 0 := by
  have hq2 := q.property.two_le
  have hq0 : q.val - 1 ≠ 0 := by omega
  obtain ⟨l, hl, hd⟩ := Nat.exists_prime_and_dvd (show q.val - 1 ≠ 1 by omega)
  let l' : Nat.Primes := ⟨l, hl⟩
  have hne : l' ≠ q := by
    intro h
    have he : l = q.val := congrArg Subtype.val h
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) hd
    omega
  intro he
  have ht := congrArg (D.gauge l') he
  rw [Places.removePrime, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smulRight_apply, map_sub, map_smul, gauge_nat D l' hq0, D.gauge_prime l' q,
    ite_eq_right hne, smul_zero, sub_zero, map_zero] at ht
  exact Nat.cast_ne_zero.mpr (hl.factorization_pos_of_dvd hq0 hd).ne' ht

/-- The anti-invariant class at the half shift. -/
def difference (q : Nat.Primes) : V :=
  D.v ((Real.sqrt q.val : ℂ) - 1) - D.v ((Real.sqrt q.val : ℂ) + 1)

/-- The invariant class at the whole shift. -/
def total (q : Nat.Primes) : V :=
  D.v ((Real.sqrt q.val : ℂ) - 1) + D.v ((Real.sqrt q.val : ℂ) + 1)

/-- The product of the two quadratic factors is the rational integer p - 1. -/
theorem total_eq (q : Nat.Primes) :
    total D q = D.v ((q.val - 1 : ℕ) : ℂ) := by
  have hp : (1 : ℝ) < q.val := by exact_mod_cast q.property.one_lt
  have hr : 1 < Real.sqrt q.val := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hp
  have hm := inv_mem (radial_mem q.val 2)
  rw [radial_two, inv_inv] at hm
  have hp1 : (Real.sqrt q.val : ℂ) - 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr hr).ne'
  have hp2 : (Real.sqrt q.val : ℂ) + 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  rw [total, ← D.bracket (sub_mem hm (one_mem _)) (add_mem hm (one_mem _)) hp1 hp2,
    mul_comm, ← sq_sub_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast, one_pow, Nat.cast_sub (le_of_lt q.property.one_lt), Nat.cast_one]

end Boundary

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
