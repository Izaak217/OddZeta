module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowOverlap
public import OddZeta.DenSpread

/-! # OddZeta.SingleRowSevenLocal · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den

/-- If a prime power is missing in the positive reduced denominator,
the corresponding scaled rational reduces to zero. -/
theorem lower_order {p d : ℕ} [hp : Fact p.Prime] {x : ℚ} (hd : ¬ p^d ∣ x.den) :
    Agree p ((p : ℚ)^d * x) 0 := by
  obtain ⟨v,z,hz,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd x.den_ne_zero p hp.out.ne_one
  have hv : v < d := by
    by_contra! h
    exact hd (he.symm ▸ dvd_mul_of_dvd_left (pow_dvd_pow p h) z)
  have hg := Good.nat hz
  have ha := ((Agree.int x.num).div hg.refl hg).kill_pow (show 0 < d-v by omega)
  convert ha using 1
  have hp0 : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  calc
    _ = (p:ℚ)^d * ((x.num:ℚ)/x.den) := by rw [Rat.num_div_den]
    _ = _ := by rw [he, Nat.cast_mul, Nat.cast_pow, pow_sub₀ _ hp0 hv.le]; ring

/-- The carried order-seven denominator missing its ninth power is on
the exact single-row test, for every integer correction. -/
theorem seven_missing {n p e : ℕ} [hp : Fact p.Prime] (h : 7 < p) (hs : 2*n < p*p)
    (ha : 0 < n%p) (hc : p ≤ 2*(n%p)) (hb : carryBound (n/p) < p)
    (a : ℤ) (hd : ¬ p^9 ∣ (point n e a).den) : Missing p 4 1 e n := by
  have hq := correction_zero a (by decide : 5*1 < 9) ha
    (by rw [pow_one]; exact central_quotient hs hc)
  have hz := (lower_order hd).sub hq
  rw [point, mul_add, add_sub_cancel_right, sub_zero] at hz
  have hbin : p ∣ n.centralBinom := by
    rw [dvd_iff_multiplicity_ne_zero (Nat.centralBinom_ne_zero n), central_value hs, ite_eq_left hc]
    exact one_ne_zero
  have hb5 : p^5 ∣ base n (1*n) := by
    rw [base, one_mul, ← two_mul, ← Nat.centralBinom_eq_two_mul_choose, pow_succ' p 4]
    exact Nat.mul_dvd_mul hbin (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_right hbin n) 4)
  have hcut := carry_cut hp.out.pos ha hc
  refine ⟨hp.out, by omega, missing_scale (by omega) hb5 ?_, n/p,n/p+1,?_,?_,carrySeed_unit hb⟩
  · simpa only [row, one_mul] using hz
  · rwa [one_mul]
  · apply Nat.lt_of_mul_lt_mul_left (a := p)
    have := hcut.right
    omega

/-- At primes outside the frame the two small shifts stay in the same
quotient and carry cells. -/
theorem unchanged {n p h e : ℕ} (hp : p.Prime) (hx : ¬ p ∣ frame 1 n (span 1 h e)) :
    0 < n%p ∧ 0 < (n+h)%p ∧ (n+h)/p = n/p ∧
    (2*(n%p) < p ↔ 2*((n+h)%p) < p) := by
  have hs : span 1 h e = 2*h+e := by unfold span; ring
  have h1 : ∀ j : ℕ, n ≤ j → j ≤ n+h → ¬p ∣ j :=
    fun j hj hu hdiv => hx (crossing_dvd (x:=n) (Or.inl rfl) hj (by omega) hdiv)
  have h2 : ∀ j : ℕ, 2*n ≤ j → j ≤ 2*(n+h) → ¬p ∣ j :=
    fun j hj hu hdiv => hx (crossing_dvd (x:=2*n) (Or.inr (Or.inl rfl)) hj (by omega) hdiv)
  have hmod (j : ℕ) (hj : n ≤ j) (hu : j ≤ n+h) : 0 < j%p :=
    Nat.pos_of_ne_zero (Nat.dvd_iff_mod_eq_zero.not.mp (h1 j hj hu))
  have ha := Nat.div_add_mod n p
  have hb := Nat.div_add_mod (n+h) p
  have hq : (n+h)/p = n/p := by
    refine le_antisymm ?_ (Nat.div_le_div_right (by omega))
    by_contra! hgt
    have hv : p*(n/p+1) ≤ p*((n+h)/p) := Nat.mul_le_mul_left p hgt
    have hm := Nat.mod_lt n hp.pos
    have heq : p*(n/p+1) = p*(n/p)+p := by ring
    exact h1 (p*(n/p+1)) (by omega) (by omega) (dvd_mul_right _ _)
  rw [hq] at hb
  refine ⟨hmod n le_rfl (by omega), hmod (n+h) (by omega) le_rfl,hq,?_,by omega⟩
  intro hc
  by_contra! ht
  have heq : p*(2*(n/p)+1) = 2*(p*(n/p))+p := by ring
  exact h2 (p*(2*(n/p)+1)) (by omega) (by omega) (dvd_mul_right _ _)

/-- A finite denominator comparison at different orders. A prime below the
two-order cap either contributes fourteen powers in the product of the two
denominators, or contributes nine powers and is supported by the initial
central binomial, or divides the explicit short witness or its clearing. -/
theorem seven_local {n p h e w : ℕ} [hp : Fact p.Prime] (hn : 0 < n)
    (hbig : 7 < p) (hs : 2*(n+h) < p*p) (hh : p ≤ 2*n) (he : e ≤ 1)
    (hb : seedBound (n/p) < p) (ht : carryBound (n/p) < p)
    (hw : (w:ℚ) = clearing 1 n h e * short 1 n h e) (i j : ℤ) :
    p^14 ∣ ((point n e i).den * (point (n+h) e j).den) *
      n.centralBinom^5 * (clearing 1 n h e * w)^14 := by
  by_cases hx : p ∣ frame 1 n (span 1 h e)
  · have hd : p ∣ clearing 1 n h e := dvd_mul_of_dvd_right (dvd_pow hx (by decide : 10 ≠ 0)) _
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left hd _) 14) _
  have hs0 : 2*n < p*p := by omega
  obtain ⟨ha,hb',hq,hcar⟩ := unchanged hp.out hx
  rcases lt_or_ge (2*(n%p)) p with hc | hc
  · refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _
    rw [show 14 = 7+7 by decide, pow_add]
    exact Nat.mul_dvd_mul (regular_point hbig hs0 ha hc he hh hb i).denominator
      (regular_point hbig hs hb' (hcar.mp hc) he (by omega) (by rwa [hq]) j).denominator
  have hd : p ∣ n.centralBinom := by
    rw [dvd_iff_multiplicity_ne_zero (Nat.centralBinom_ne_zero n), central_value hs0, ite_eq_left hc]
    exact one_ne_zero
  by_cases ht' : p^9 ∣ (point n e i).den * (point (n+h) e j).den
  · refine dvd_mul_of_dvd_left ?_ _
    rw [show 14 = 9+5 by decide, pow_add]
    exact Nat.mul_dvd_mul ht' (pow_dvd_pow_of_dvd hd 5)
  have hleft := seven_missing hbig hs0 ha hc ht i (fun hd' => ht' (dvd_mul_of_dvd_left hd' _))
  have hright := seven_missing hbig hs hb' (not_lt.mp (hcar.not.mp (not_lt.mpr hc)))
    (by rwa [hq]) j (fun hd' => ht' (dvd_mul_of_dvd_right hd' _))
  exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (missing_dvd one_pos hn hleft hright hw) 14) _

end OddZeta.SingleRow

#lint+ docBlameThm

