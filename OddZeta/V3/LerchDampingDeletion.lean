module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingNorm
public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Deletion of nonprimitive prime ideals at odd unramified places · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open Polynomial

variable {R : Type*} [CommRing R] [IsDomain R] {p n m : ℕ}

omit [IsDomain R] in
/-- At an unramified prime the rational prime p generates the maximal ideal
of its local ring. A p-th power reducing to one already has base reducing to one. -/
theorem prime_power_reduces (hp : p.Prime) (hp' : Prime (p : R))
    {z : R} (hz : (p : R) ∣ z ^ p - 1) : (p : R) ∣ z - 1 := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (z - 1) 1
  rw [sub_add_cancel, one_pow, mul_one] at hr
  apply hp'.dvd_of_dvd_pow (n := p)
  rw [hr, add_right_comm, add_sub_cancel_right] at hz
  exact (dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right (p : R) (z - 1)) r)).mp hz

/-- At such an odd prime dividing m, any factor of the m-th cyclotomic
value contains at most one copy of the prime. This uses the local ring, so it
does not require the global prime ideal to be principal. -/
theorem deleted_exponent (hp : p.Prime) (hp' : Prime (p : R)) (hodd : Odd p)
    (hm : 0 < m) (hd : p ∣ m) (z : R) (hz : ∀ n : ℕ, 0 < n → z ^ n ≠ 1)
    {C : R} (hC : C ∣ (cyclotomic m R).eval z) :
    emultiplicity (p : R) C ≤ 1 := by
  obtain ⟨k, hk⟩ := hd
  have hk' : 0 < k := Nat.pos_of_ne_zero fun h => hm.ne' (by rw [hk, h, mul_zero])
  have hm' : m = k * p := hk.trans (mul_comm _ _)
  have hdiv : k ∈ m.properDivisors := by
    rw [Nat.mem_properDivisors, hm']
    exact ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right hk' hp.one_lt⟩
  have ht := map_dvd (evalRingHom z) (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd R hdiv)
  simp only [coe_evalRingHom, eval_mul, eval_sub, eval_pow, eval_X, eval_one] at ht
  have hd' : (z ^ k - 1) * C ∣ z ^ m - 1 := (mul_dvd_mul_left _ hC).trans ht
  rw [hm', pow_mul] at hd'
  by_cases h : (p : R) ∣ C
  · have hr := prime_power_reduces hp hp' (h.trans ((dvd_mul_left _ _).trans hd'))
    have hn : ¬(p : R) ∣ z ^ k := by
      intro h'
      exact hp'.not_isUnit (isUnit_of_dvd_one (by simpa only [sub_sub_cancel] using dvd_sub h' hr))
    have he := emultiplicity_geom_sum₂_eq_one hp' hodd hr hn
    apply le_trans _ he.le
    apply emultiplicity_le_emultiplicity_of_dvd_right
    apply (mul_dvd_mul_iff_left (sub_ne_zero.mpr (hz k hk'))).mp
    rw [mul_comm (z ^ k - 1) (∑ _ ∈ _, _), geom_sum₂_mul, one_pow]
    exact hd'
  · rw [emultiplicity_eq_zero.mpr h]
    exact zero_le_one

/-- One single exponent bound per local orbit factor suffices even when many
ideals divide the same rational prime. -/
theorem deleted_norm {d : ℕ} (D : Ideals d) (S : Finset ℕ)
    (hS : ∀ i ∈ D.places, D.base i ∈ S)
    (hm : 0 < m) (hodd : ∀ p ∈ S, Odd p) (hd : ∀ p ∈ S, p ∣ m)
    (hr : ∀ i ∈ D.places, ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R),
      Prime (D.base i : R) ∧ ∃ z C : R, (∀ n : ℕ, 0 < n → z ^ n ≠ 1) ∧
        C ∣ (cyclotomic m R).eval z ∧ emultiplicity (D.base i : R) C = D.count i) :
    D.mass ∣ (∏ p ∈ S, p) ^ d := by
  apply D.simple_dvd S hS
  intro i hi
  obtain ⟨R, hR, hR', hp', z, C, hz, hC, he⟩ := hr i hi
  have h := deleted_exponent (D.prime i hi) hp' (hodd _ (hS i hi)) hm (hd _ (hS i hi)) z hz hC
  rw [he] at h
  exact_mod_cast h


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
