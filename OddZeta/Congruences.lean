module

import Batteries.Tactic.Lint
public import OddZeta.Residues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public import OddZeta.Integrals
import Mathlib.Tactic.NormNum
public import OddZeta.Arithmetic
import Mathlib.Tactic.Positivity
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Linarith
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Lemmas

/-! # OddZeta.Congruences · v0.2.0 -/

@[expose] public section

/-! ## Descent at the aligned starting point pm+1 (§5) -/

namespace OddZeta.Kernel.Den
open Finset

variable {p m a n : ℕ} [hp : Fact p.Prime]

/-- An initial segment ending at pm+a contains exactly the m positive multiples of p. -/
theorem initial_cut (p m a : ℕ) (ha : a < p) : Cut p 1 (p*m+a) 0 m := by
  constructor <;> simp only [Nat.zero_add,Nat.mul_zero,Nat.mul_add,Nat.mul_one] <;> omega

/-- Sum a congruence that vanishes away from the positive multiples of p. -/
theorem descend_sum (hc : Cut p 1 n 0 m) (f g : ℕ → ℚ)
    (hz : ∀ q, 0 < q → q ≤ n → ¬p ∣ q → Agree p (f q) 0)
    (hm : ∀ l, 0 < l → l ≤ m → Agree p (f (p*l)) (g l)) :
    Agree p (∑ j ∈ range n, f (j+1)) (∑ i ∈ range m, g (i+1)) := by
  have he : (∑ j ∈ range n with p ∣ j+1, f (j+1)) =
      ∑ i ∈ range m, f (p*(i+1)) := by
    simpa only [Nat.zero_add,Nat.add_comm 1] using hc.sum f
  have hk : Agree p (∑ j ∈ range n with ¬p ∣ j+1, f (j+1)) 0 := by
    have hw : Agree p (∑ j ∈ range n with ¬p ∣ j+1, f (j+1))
        (∑ _j ∈ (range n).filter (fun j => ¬p ∣ j+1), (0 : ℚ)) := by
      apply Agree.sum
      intro j hj
      obtain ⟨hj,ha⟩ := mem_filter.mp hj
      rw [mem_range] at hj
      exact hz _ (by omega) (by omega) ha
    simpa only [sum_const_zero] using hw
  rw [← sum_filter_add_sum_filter_not (range n) (fun j => p ∣ j+1) (fun j => f (j+1)), he]
  have hy : Agree p (∑ i ∈ range m, f (p*(i+1))) (∑ i ∈ range m, g (i+1)) := by
    apply Agree.sum
    intro i hi
    exact hm _ (Nat.succ_pos i) (mem_range.mp hi)
  simpa only [add_zero] using hy.add hk

/-- The seventh harmonic base term reduces to the shorter initial interval. -/
theorem harmonic_descend (hs : m < p) :
    Agree p ((p : ℚ)^7 * H 7 (p*m)) (H 7 m) := by
  let f := fun j : ℕ => ((p : ℚ) / j)^7
  let g := fun j : ℕ => ((1 : ℚ) / j)^7
  have hc : Cut p 1 (p*m) 0 m := by simpa using initial_cut p m 0 hp.out.pos
  have hh : Agree p (∑ j ∈ range (p*m), f (j+1)) (∑ i ∈ range m, g (i+1)) := by
    apply descend_sum hc f g
    · intro q _ _ hq
      simpa only [zero_pow (by decide : 7 ≠ 0)] using (ratio_zero hq).pow 7
    · intro l hl hle
      unfold f g
      rw [Nat.cast_mul, div_mul_eq_div_div, div_self (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
      exact (Agree.one.div (Good.small hl (by omega : l < p)).refl
        (Good.small hl (by omega))).pow _
  simpa only [H, mul_sum, f, g, div_pow, one_pow, Nat.cast_add, Nat.cast_one, mul_one_div]
    using hh

/-- The central descent theorem before moving the starting point. -/
theorem aligned (h : 7 < p) (ha : 2*a < p) (hm : 2*m < p) :
    Agree p ((p : ℚ)^7 * R 4 (p*m+1) (p*m+a)) (R 4 (m+1) m) := by
  have hs := twice_lt_square ha hm
  rw [R_vertical, R_vertical m m, mul_add, mul_sum]
  refine (harmonic_descend (by omega)).add ?_
  apply descend_sum (initial_cut p m a (by omega))
    (fun q => (p : ℚ)^7 * vertical (p*m+1) q) (vertical (m+1))
  · intro q hq hqn hnd
    exact vertical_zero h hq hnd (by omega) (by omega)
  · intro l hl hle
    exact vertical_reduce h hl (by omega) (by omega)

end OddZeta.Kernel.Den

/-! ## Descent at every uncarried entrance (§5)

Every starting index from pm+1 to pm+a+1 has the same scaled
seventh-order residue. This includes both adjacent rows of the paper.
-/

namespace OddZeta.Kernel.Den
open Finset PowerSeries

variable {p n u m a e r : ℕ} [hp : Fact p.Prime]

/-- A start in an incomplete block has nonzero residue. -/
theorem abscissa_unit (ha : 0 < a) (hs : a < p) (m : ℕ) :
    Good p ((p*m+a : ℕ) : ℚ) := by
  apply Good.nat
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  exact ha.ne'

/-- Integrality of the centered kernel for two individually regular starts. -/
theorem G_integral (hu : 0 < u) (hs : u+n < p*p)
    (h₁ : Good p u) (h₂ : Good p ((u+n).choose n)) :
    let s := rescale (p : ℚ) (G n u)
    Match p s s := by
  dsimp only
  rw [G, map_mul, map_add, map_mul, map_ofNat, map_natCast, rescale_D, F_rescale _ _ hu]
  have ht : Match p 2 2 := by simpa only [Nat.cast_ofNat] using Match.nat (p := p) 2
  have hf : Good p (factor n u) := (h₁.mul h₂).inv
  exact ((ht.mul ((Match.nat u).sub Match.scaledX.left)).add (Match.nat n)).mul
    ((Match.const (hf.pow _).refl).mul (band_integral hu hs))

/-- A horizontal step inside the incomplete uncarried block vanishes after scaling. -/
theorem horizontal_zero (h : 7 < p) (ha : 2*a < p) (hm : 2*m < p) (hr : r < a) :
    Agree p ((p : ℚ)^7 * horizontal (p*m+1+r) (p*m+a)) 0 := by
  have hd := twice_lt_square ha hm
  have hl : p*m+1+r + (p*m+a) < p*p := by omega
  have hu : 0 < p*m+1+r := by omega
  have ha' : (p*m+a)%p = a := by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega : a < p)]
  have hr' : (p*m+1+r)%p = 1+r := by
    rw [Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1+r < p)]
  have h₁ : Good p ((p*m+1+r : ℕ) : ℚ) := by
    rw [Nat.add_assoc]
    exact abscissa_unit (by omega) (by omega) m
  have h₂ := binom_good hl (by omega)
  have h4 := G_integral hu hl h₁ h₂ 4
  rw [coeff_rescale] at h4
  have ht := (Good.sixty h).mul (Z_unit (by omega) hd (by omega))
  have hw := (h4.div ht.refl ht).kill_pow (by decide : 0 < 3)
  rw [horizontal_eq hu]
  convert hw using 1
  ring

/-- Scaled congruence on the complete range of starts from pm+1 to n+1. -/
theorem block_descent (h : 7 < p) (ha : 2*a < p) (hm : 2*m < p) (hr : r ≤ a) :
    Agree p ((p : ℚ)^7 * R 4 (p*m+1+r) (p*m+a)) (R 4 (m+1) m) := by
  rw [R_horizontal, mul_add, mul_sum]
  have hz : Agree p (∑ j ∈ range r, (p : ℚ)^7 * horizontal (p*m+1+j) (p*m+a)) 0 := by
    have hw : Agree p (∑ j ∈ range r, (p : ℚ)^7 * horizontal (p*m+1+j) (p*m+a))
        (∑ _ ∈ range r, (0 : ℚ)) :=
      Agree.sum (fun j hj => horizontal_zero h ha hm (lt_of_lt_of_le (mem_range.mp hj) hr))
    simpa only [sum_const_zero] using hw
  simpa only [add_zero] using (aligned h ha hm).add hz

/-- The no-carry congruence at the two specified starting indices. -/
theorem no_carry (h : 7 < p) (hs : 2*n < p*p) (ha : 0 < n%p)
    (hc : 2*(n%p) < p) (he : e ≤ 1) :
    Agree p ((p : ℚ)^7 * R 4 (n+e) n) (R 4 (n/p+1) (n/p)) := by
  have hn := Nat.div_add_mod n p
  have hm : 2*(n/p) < p := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    rw [mul_left_comm]
    omega
  have hw := block_descent h hc hm (show n%p+e-1 ≤ n%p by omega)
  rw [show p*(n/p)+1+(n%p+e-1) = n+e by omega, hn] at hw
  exact hw

/-- The smaller-row rational whose nonzero residue forces the final seventh power. -/
noncomputable def seed (m : ℕ) : ℚ := R 4 (m+1) m

/-- An explicit integer bound guaranteeing that a fixed smaller row is a unit. -/
noncomputable def seedBound (m : ℕ) : ℕ := max (seed m).num.natAbs (seed m).den

/-- This is the only size restriction involving the smaller row. -/
theorem seed_unit (hm : 0 < m) (hs : seedBound m < p) : Good p (seed m) :=
  Good.large (smaller_pos m hm).ne' ((le_max_left _ _).trans_lt hs)
    ((le_max_right _ _).trans_lt hs)

/-- The true reduced rational on either uncarried row has exact valuation -7. -/
theorem no_carry_good (h : 7 < p) (hs : 2*n < p*p) (ha : 0 < n%p)
    (hc : 2*(n%p) < p) (he : e ≤ 1) (hh : p ≤ 2*n) (hb : seedBound (n/p) < p) :
    Good p ((p : ℚ)^7 * R 4 (n+e) n) := by
  have hm : 0 < n/p := by
    apply Nat.div_pos _ hp.out.pos
    by_contra! hz
    rw [Nat.mod_eq_of_lt hz] at hc
    omega
  exact (no_carry h hs ha hc he).good (seed_unit hm hb)

end OddZeta.Kernel.Den

/-! ## The fourth coefficient on a carried row (§5)

The whole series is reduced after multiplication by the exact
normalizing power of p. This proves the ninth-power assertion
directly on the adjacent difference of the rational approximants.
-/

namespace OddZeta.Kernel.Den
open Finset PowerSeries

/-- The fixed smaller coefficient governing the carried case. -/
noncomputable def carrySeed (m : ℕ) : ℚ := coeff 4 (band 1 (m+1) (m+1))

/-- A finite threshold for that coefficient to be a unit. -/
noncomputable def carryBound (m : ℕ) : ℕ :=
  max (carrySeed m).num.natAbs (carrySeed m).den

/-- All coefficients of this normalized product are strictly positive. -/
theorem band_pos {u : ℕ} (hu : 0 < u) (n k : ℕ) :
    0 < coeff k (band 1 u (n+1)) := by
  have he : F n u = C ((factor n u)^4) * band 1 u (n+1) := by
    simpa only [rescale_one, RingHom.id_apply] using F_rescale 1 n hu
  have ht := tail_nonneg n u
  have hh : 0 < coeff k (F n u) :=
    coeff_pos_mul (pole_pow_pos hu 3) ht.1 ht.2 k
  rw [he, coeff_C_mul] at hh
  exact pos_of_mul_pos_right hh (by positivity)

/-- No accidental zero is possible at any smaller index, including m=0. -/
theorem carrySeed_pos (m : ℕ) : 0 < carrySeed m := band_pos (Nat.succ_pos m) m 4

/-- The inverse of the normalized binomial product. -/
def gain (p n : ℕ) : ℚ := ((n : ℚ) * ((n.centralBinom : ℚ)/p))⁻¹

/-- Removing the single prime factor of the binomial. -/
theorem factor_gain (p n : ℕ) : (p : ℚ) * factor n n = gain p n := by
  rw [gain, factor, Nat.centralBinom_eq_two_mul_choose, two_mul, ← mul_div_assoc, inv_div,
    div_eq_mul_inv]

/-- Signed integer window of multiples of p in [n,2n]. -/
theorem carry_cut {n p : ℕ} (hp : 0 < p) (ha : 0 < n%p) (hc : p ≤ 2*(n%p)) :
    Cut p n (n+1) (n/p) (n/p+1) := by
  have hn := Nat.div_add_mod n p
  have hr := Nat.mod_lt n hp
  constructor <;> first | omega | (simp only [Nat.mul_add, Nat.mul_one]; omega)

variable {p n m : ℕ} [hp : Fact p.Prime]

/-- The fixed coefficient is a unit at all sufficiently large primes. -/
theorem carrySeed_unit (hb : carryBound m < p) : Good p (carrySeed m) :=
  Good.large (carrySeed_pos m).ne' ((le_max_left _ _).trans_lt hb)
    ((le_max_right _ _).trans_lt hb)

/-- The normalized binomial product is also a unit. -/
theorem gain_good (hs : 2*n < p*p) (ha : 0 < n%p) (hc : p ≤ 2*(n%p)) :
    Good p (gain p n) := by
  have hn : Good p n := Good.nat (Nat.dvd_iff_mod_eq_zero.not.mpr ha.ne')
  exact (hn.mul (central_quotient hs hc)).inv

/-- The linear multiplier in G reduces to the constant 3n. -/
theorem multiplier (n : ℕ) :
    Match p (rescale (p : ℚ) (2*D n+n)) (C (3*(n : ℚ))) := by
  have ht : Match p 2 2 := by simpa only [Nat.cast_ofNat] using Match.nat (p := p) 2
  rw [map_add, map_mul, map_ofNat, map_natCast, rescale_D, map_mul, map_ofNat,
    map_natCast C n, show (3 : ℚ⟦X⟧)*n = 2*(n-0)+n by ring]
  exact (ht.mul ((Match.nat _).sub Match.scaledX)).add (Match.nat _)

/-- The full centered series after scaling by p⁴. -/
theorem carried_series (hs : 2*n < p*p) (ha : 0 < n%p) (hc : p ≤ 2*(n%p)) :
    Match p (C ((p : ℚ)^4) * rescale (p : ℚ) (G n n))
      (C (3 * (n : ℚ) * gain p n ^ 4) * band 1 (n/p+1) (n/p+1)) := by
  have hcut := carry_cut hp.out.pos ha hc
  have hm : n/p+(n/p+1) < p := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    have := hcut.right
    omega
  have hn := lt_of_lt_of_le ha (Nat.mod_le n p)
  rw [G, map_mul, mul_left_comm, F_rescale _ _ hn, ← mul_assoc (C ((p : ℚ)^4)),
    ← map_mul, ← mul_pow, factor_gain, map_mul C (3 * (n : ℚ)), mul_assoc (C (3 * (n : ℚ)))]
  exact (multiplier n).mul
    ((Match.const ((gain_good hs ha hc).pow 4).refl).mul (band_reduction hcut hm))

/-- The fourth Taylor coefficient of G has valuation -8. -/
theorem carried_fourth (h : 7 < p) (hs : 2*n < p*p) (ha : 0 < n%p)
    (hc : p ≤ 2*(n%p)) (hb : carryBound (n/p) < p) :
    Good p ((p : ℚ)^8 * coeff 4 (G n n)) := by
  have hr := carried_series hs ha hc 4
  rw [coeff_C_mul, coeff_rescale, ← mul_assoc, ← pow_add, coeff_C_mul] at hr
  have hn : Good p n := Good.nat (Nat.dvd_iff_mod_eq_zero.not.mpr ha.ne')
  exact hr.good ((((Good.three (by omega)).mul hn).mul
    ((gain_good hs ha hc).pow 4)).mul (carrySeed_unit hb))

/-- The adjacent difference of the actual order-seven rows has exact
valuation -9 after accounting for the one power in Z_n. -/
theorem carry_good (h : 7 < p) (hs : 2*n < p*p) (ha : 0 < n%p)
    (hc : p ≤ 2*(n%p)) (hb : carryBound (n/p) < p) :
    Good p ((p : ℚ)^9 * horizontal n n) := by
  have hg := (carried_fourth h hs ha hc hb).div
    ((Good.sixty h).mul (Z_quotient (by omega) hs hc))
  rw [horizontal_eq (ha.trans_le (Nat.mod_le n p))]
  convert hg using 1
  rw [← mul_div_assoc (60 : ℚ) (Z n), div_div_eq_mul_div]
  ring

end OddZeta.Kernel.Den

/-! ## A longer interval of horizontal descent (§5)

For every n with 2n < p² write n = pm+a. The congruence holds from
pm+1 through (m+1)p−a, even when the final central binomial has a carry.
-/

namespace OddZeta.Kernel.Den
open PowerSeries Finset

variable {p n m a r : ℕ} [hp : Fact p.Prime]

omit hp in
/-- The high digit never has a carry under the stated size bound. -/
theorem upper_digit (hs : 2*n < p*p) : 2*(n/p) < p := by
  have hn := Nat.div_add_mod n p
  apply Nat.lt_of_mul_lt_mul_left (a := p)
  rw [mul_left_comm]
  omega

/-- Aligned start at any low digit. -/
theorem aligned_all (h : 7 < p) (hs : 2*n < p*p) :
    Agree p ((p : ℚ)^7 * R 4 (p*(n/p)+1) n) (R 4 (n/p+1) (n/p)) := by
  have hm := upper_digit hs
  have hn := Nat.div_add_mod n p
  have hc : Cut p 1 n 0 (n/p) := by
    have ha := initial_cut p (n/p) (n%p) (Nat.mod_lt n hp.out.pos)
    rw [hn] at ha
    exact ha
  rw [R_vertical, R_vertical (n/p) (n/p), mul_add, mul_sum]
  refine (harmonic_descend (by omega)).add ?_
  apply descend_sum hc (fun q => (p : ℚ)^7 * vertical (p*(n/p)+1) q) (vertical (n/p+1))
  · intro q hq hqn hnd
    exact vertical_zero h hq hnd (by omega) (by omega)
  · intro l hl hle
    exact vertical_reduce h hl (by omega) (by omega)

/-- The p⁷-scaled horizontal step still vanishes with one possible
power of p in the denominator Z_n. -/
theorem horizontal_regular (h : 7 < p) (hs : 2*n < p*p) (hr : 1+r+n%p < p) :
    Agree p ((p : ℚ)^7 * horizontal (p*(n/p)+1+r) n) 0 := by
  have hn := Nat.div_add_mod n p
  have hm := upper_digit hs
  have hpp := Nat.mul_le_mul_left p (show 2*(n/p)+1 ≤ p by omega)
  rw [Nat.mul_add, Nat.mul_one, mul_left_comm p 2] at hpp
  have hl : p*(n/p)+1+r+n < p*p := by omega
  have hu : 0 < p*(n/p)+1+r := by omega
  have hr' : (p*(n/p)+1+r)%p = 1+r := by
    rw [Nat.add_assoc, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1+r < p)]
  have h₁ : Good p ((p*(n/p)+1+r : ℕ) : ℚ) := by
    rw [Nat.add_assoc]
    exact abscissa_unit (by omega) (by omega) _
  have h₂ := binom_good hl (by omega)
  have h4 := G_integral hu hl h₁ h₂ 4
  rw [coeff_rescale] at h4
  have hz := inv_Z_integral (by omega) hs
  have ht := Good.sixty h
  have hw := ((h4.mul hz).div ht.refl ht).kill_pow (by decide : 0 < 2)
  rw [horizontal_eq hu]
  convert hw using 1
  ring

/-- Descent for all starts pm+1 ≤ u ≤ (m+1)p-a, with no condition on
the low-digit carry and no exclusion of p dividing n. -/
theorem full_window {u : ℕ} (h : 7 < p) (hs : 2*n < p*p)
    (h₁ : p*(n/p) < u) (h₂ : u+n%p ≤ p*(n/p+1)) :
    Agree p ((p : ℚ)^7 * R 4 u n) (R 4 (n/p+1) (n/p)) := by
  let d := u-(p*(n/p)+1)
  have hd : p*(n/p)+1+d = u := Nat.add_sub_of_le h₁
  rw [Nat.mul_add, Nat.mul_one] at h₂
  have hz : Agree p (∑ j ∈ range d, (p : ℚ)^7 * horizontal (p*(n/p)+1+j) n) 0 := by
    have hw : Agree p (∑ j ∈ range d, (p : ℚ)^7 * horizontal (p*(n/p)+1+j) n)
        (∑ _ ∈ range d, (0 : ℚ)) := by
      apply Agree.sum
      intro j hj
      rw [mem_range] at hj
      exact horizontal_regular h hs (by omega)
    simpa only [sum_const_zero] using hw
  rw [← hd, R_horizontal, mul_add, mul_sum]
  simpa only [add_zero] using (aligned_all h hs).add hz

end OddZeta.Kernel.Den

/-! ## Reduced denominators with arbitrary integer corrections (§5)

One local divisibility statement covers both kinds of primes. The same
grid size is used in both rows. The pair of integers is arbitrary.
-/

namespace OddZeta.Kernel.Den

/-- Corrected rational in the row with displacement e. -/
noncomputable def point (n e : ℕ) (m : ℤ) : ℚ := R 4 (n+e) n + (m : ℚ) / gridSize n

/-- Product of the actual positive reduced denominators. -/
noncomputable def productDen (n : ℕ) (i j : ℤ) : ℕ :=
  (point n 0 i).den * (point n 1 j).den

/-- A transparent formula for the rational grid with no natural truncation. -/
theorem grid_formula (n : ℕ) :
    (gridSize n : ℚ) = (n : ℚ)^4 * n.centralBinom^5 / 2 := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (gridSize_twice n)
  push_cast at h
  rw [eq_div_iff (by norm_num : (2 : ℚ) ≠ 0), mul_comm]
  exact h

/-- Move a known scale from the numerator to the binomial factor in the denominator. -/
theorem move_scale (n : ℕ) (m : ℤ) (s : ℚ) :
    s^5 * ((m : ℚ) / gridSize n) =
      (2*m : ℚ) / ((n : ℚ)^4 * ((n.centralBinom : ℚ)/s)^5) := by
  rw [grid_formula, div_pow]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

variable {p n e : ℕ} [hp : Fact p.Prime]

/-- The grid contributes no residue at any scale strictly above its own. -/
theorem correction_zero (m : ℤ) {d c : ℕ} (hd : 5*c < d) (ha : 0 < n%p)
    (hb : Good p ((n.centralBinom : ℚ) / (p : ℚ)^c)) :
    Agree p ((p : ℚ)^d * ((m : ℚ)/gridSize n)) 0 := by
  have hn : Good p n := Good.nat (Nat.dvd_iff_mod_eq_zero.not.mpr ha.ne')
  have hg := (hn.pow 4).mul (hb.pow 5)
  have ht : Agree p 2 2 := by simpa only [Nat.cast_ofNat] using Agree.nat (p := p) 2
  have hw := ((ht.mul (Agree.int m)).div hg.refl hg).kill_pow (by omega : 0 < d-5*c)
  rw [show d = (d-5*c)+c*5 by rw [mul_comm c]; omega, pow_add, pow_mul, mul_assoc, move_scale]
  exact hw

/-- In the absence of a carry each corrected row has exact valuation -7. -/
theorem regular_point (h : 7 < p) (hs : 2*n < p*p) (ha : 0 < n%p)
    (hc : 2*(n%p) < p) (he : e ≤ 1) (hh : p ≤ 2*n) (hb : seedBound (n/p) < p)
    (m : ℤ) : Good p ((p : ℚ)^7 * point n e m) := by
  have hu := no_carry_good h hs ha hc he hh hb
  have hq := correction_zero m (by decide : 5*0 < 7) ha
    (by rw [pow_zero, div_one]; exact central_good hs hc)
  rw [point, mul_add]
  apply Agree.good _ hu
  simpa only [add_zero] using hu.refl.add hq

/-- On a carried row the difference of any two corrected numbers has exact valuation -9. -/
theorem carried_points (h : 7 < p) (hs : 2*n < p*p) (ha : 0 < n%p)
    (hc : p ≤ 2*(n%p)) (hb : carryBound (n/p) < p) (i j : ℤ) :
    Good p ((p : ℚ)^9 * (point n 1 j - point n 0 i)) := by
  have hu := carry_good h hs ha hc hb
  have hq := correction_zero (j-i) (by decide : 5*1 < 9) ha
    (by rw [pow_one]; exact central_quotient hs hc)
  have he : point n 1 j - point n 0 i = horizontal n n + ((j-i : ℤ) : ℚ) / gridSize n := by
    rw [point, point, horizontal, Nat.add_zero, Int.cast_sub]
    ring
  rw [he, mul_add]
  apply Agree.good _ hu
  simpa only [add_zero] using hu.refl.add hq

/-- The ninth power survives in the product of the reduced denominators. -/
theorem carried_product (h : 7 < p) (hs : 2*n < p*p) (ha : 0 < n%p)
    (hc : p ≤ 2*(n%p)) (hb : carryBound (n/p) < p) (i j : ℤ) :
    p^9 ∣ productDen n i j := by
  rw [productDen, mul_comm]
  exact (carried_points h hs ha hc hb i j).denominator.trans (Rat.sub_den_dvd _ _)

/-- A unified divisibility for all primes in the long band.
Primes dividing n are absorbed into the explicit n^14 factor. -/
theorem local_divisibility (h : 7 < p) (hs : 2*n < p*p) (hh : p ≤ 2*n)
    (hb : seedBound (n/p) < p) (ht : carryBound (n/p) < p) (i j : ℤ) :
    p^14 ∣ productDen n i j * n.centralBinom^5 * n^14 := by
  by_cases hd : p ∣ n
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd 14) _
  have ha : 0 < n%p := Nat.pos_of_ne_zero (Nat.dvd_iff_mod_eq_zero.not.mp hd)
  apply dvd_mul_of_dvd_left
  rcases lt_or_ge (2*(n%p)) p with hc | hc
  · apply dvd_mul_of_dvd_left
    rw [productDen, show 14 = 7+7 by decide, pow_add]
    exact Nat.mul_dvd_mul (regular_point h hs ha hc (by decide) hh hb i).denominator
      (regular_point h hs ha hc (by decide) hh hb j).denominator
  · have hc' : p ∣ n.centralBinom := by
      rw [dvd_iff_multiplicity_ne_zero (Nat.centralBinom_ne_zero n), central_value hs,
        ite_eq_left hc]
      exact one_ne_zero
    rw [show 14 = 9+5 by decide, pow_add]
    exact Nat.mul_dvd_mul (carried_product h hs ha hc ht i j) (pow_dvd_pow_of_dvd hc' 5)

end OddZeta.Kernel.Den

/-! ## A finite divisibility supplying the main constant (§5)

The lost five powers at a carry are absorbed into the fifth power of
the central binomial coefficient. This avoids separate prime counts
by type and the need for Stirling in the denominator lower bound.
-/

namespace OddZeta.Kernel.Den
open Finset Real

/-- A common size bound for all high digits m < M. -/
noncomputable def bound (M : ℕ) : ℕ :=
  max 7 (max (2*M) ((range M).sup (fun m => max (seedBound m) (carryBound m))))

/-- A prime in the long band meets all the local inequalities, uniformly
for the corrections, once n is larger than a fixed threshold. -/
theorem band_prime {M n p : ℕ} (hM : 0 < M) (hn : bound M*M ≤ n)
    (hp : p.Prime) (hlo : n/M < p) (hhi : p ≤ 2*n) (i j : ℤ) :
    p^14 ∣ productDen n i j * n.centralBinom^5 * n^14 := by
  have : Fact p.Prime := ⟨hp⟩
  have hb : bound M < p := lt_of_le_of_lt ((Nat.le_div_iff_mul_le hM).mpr hn) hlo
  have hs : n < p*M := (Nat.div_lt_iff_lt_mul hM).mp hlo
  have hm : n/p < M := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rw [mul_comm]; exact hs)
  have hu := le_sup (f := fun m => max (seedBound m) (carryBound m))
    (mem_range.mpr hm)
  unfold bound at hb
  have hq : 2*n < p*p := by
    have h1 := Nat.mul_lt_mul_of_pos_left hs (by decide : 0 < 2)
    rw [mul_left_comm] at h1
    exact h1.trans (Nat.mul_lt_mul_of_pos_left (by omega) hp.pos)
  exact local_divisibility (by omega) hq hhi (by omega) (by omega) i j

/-- Distinct prime powers dividing an integer do so simultaneously. -/
theorem prime_product {s : Finset ℕ} {a k : ℕ} (hs : ∀ p ∈ s, Nat.Prime p)
    (hd : ∀ p ∈ s, p^k ∣ a) : (∏ p ∈ s, p)^k ∣ a := by
  rw [← prod_pow]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp]
    have hc : Nat.Coprime (p^k) (∏ q ∈ s, q^k) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have he : p ≠ q := by rintro rfl; exact hp hq
      exact ((Nat.coprime_primes (hs p (mem_insert_self _ _))
        (hs q (mem_insert_of_mem hq))).mpr he).pow _ _
    exact hc.mul_dvd_of_dvd_of_dvd (hd p (mem_insert_self _ _))
      (ih (fun q hq => hs q (mem_insert_of_mem hq))
        (fun q hq => hd q (mem_insert_of_mem hq)))

/-- Simultaneous finite divisibility with no distributional error term. -/
theorem primorial_divisibility {M n : ℕ} (hM : 0 < M) (hn : bound M*M ≤ n) (i j : ℤ) :
    primorial (2*n)^14 ∣
      productDen n i j * n.centralBinom^5 * n^14 * primorial (n/M)^14 := by
  rw [primorial_eq_prod_primesLE]
  apply prime_product (fun _ hp => (Nat.mem_primesLE.mp hp).2)
  intro p hp
  obtain ⟨hhi,hp⟩ := Nat.mem_primesLE.mp hp
  rcases le_or_gt p (n/M) with h | h
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_primorial_iff.mpr h) 14) _
  · exact dvd_mul_of_dvd_left (band_prime hM hn hp h hhi i j) _

/-- Positivity for taking logarithms of actual reduced denominators. -/
theorem productDen_pos (n : ℕ) (i j : ℤ) : 0 < productDen n i j :=
  Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)

/-- Elementary upper bound for the contribution of the central binomial. -/
theorem log_central_le (n : ℕ) :
    log n.centralBinom ≤ 2*(n : ℝ)*log 2 := by
  have h := log_le_log (Nat.cast_pos.mpr (Nat.centralBinom_pos n))
    (Nat.cast_le (α := ℝ) |>.mpr (Nat.centralBinom_le_four_pow n))
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow,
    show (4 : ℝ) = 2^2 by norm_num, log_pow] at h
  norm_num at h
  linarith

/-- Exact conversion of the primorial to the first Chebyshev function. -/
theorem primorial_log (n : ℕ) : log (primorial n) = Chebyshev.theta n := by
  rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]

/-- A finite lower bound, already uniform in both integer corrections. -/
theorem log_finite {M n : ℕ} (hM : 0 < M) (hn : bound M*M ≤ n) (hn' : 0 < n)
    (i j : ℤ) :
    14*Chebyshev.theta (2*(n : ℝ)) - 10*(n : ℝ)*log 2 - 14*log n -
      14*log 4*((n : ℝ)/M) ≤ log (productDen n i j) := by
  have hx := productDen_pos n i j
  have ht := Nat.centralBinom_pos n
  have hu := primorial_pos (n/M)
  have hc := primorial_pos (2*n)
  have hlo : 0 < primorial (2*n)^14 := by positivity
  have hhi : 0 < productDen n i j * n.centralBinom^5 * n^14 * primorial (n/M)^14 := by
    positivity
  have he := log_le_log (Nat.cast_pos (α := ℝ) |>.mpr hlo)
    (Nat.cast_le.mpr (Nat.le_of_dvd hhi (primorial_divisibility hM hn i j)))
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_pow, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_pow,
    primorial_log, primorial_log, Nat.cast_mul] at he
  norm_num at he
  have hw : Chebyshev.theta ((n/M : ℕ) : ℝ) ≤ log 4 * ((n : ℝ)/M) :=
    (Chebyshev.theta_le_log4_mul_x (by positivity)).trans
      (mul_le_mul_of_nonneg_left Nat.cast_div_le (Real.log_nonneg (by norm_num)))
  linarith only [he, hw, log_central_le n]

end OddZeta.Kernel.Den

/-! ## The unconditional denominator bound of §5

Only the ordinary prime number theorem is needed here. It is imported
as the proved theorem Chebyshev.tendsto_theta_div_atTop.
-/

namespace OddZeta.Kernel.Den
open Real Filter Topology

/-- Exponential growth constant for the product of reduced denominators. -/
noncomputable def rate : ℝ := 28 - 10*log 2

/-- Main term per row before discarding the short initial segment. -/
noncomputable def mainTerm (n : ℕ) : ℝ :=
  28*(Chebyshev.theta (2*(n : ℝ))/(2*(n : ℝ))) - 10*log 2 - 14*(log n / n)

/-- The sole prime-distribution limit used in the proof. -/
theorem mainTerm_limit : Tendsto mainTerm atTop (𝓝 rate) := by
  have ht : Tendsto (fun n : ℕ => Chebyshev.theta (2*(n : ℝ))/(2*(n : ℝ)))
      atTop (𝓝 1) :=
    Chebyshev.tendsto_theta_div_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hl : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have he := ((ht.const_mul 28).sub (tendsto_const_nhds (x := 10*log 2))).sub
    (hl.const_mul 14)
  unfold mainTerm rate
  simpa only [mul_one, mul_zero, sub_zero] using he

/-- The finite lower bound written with the main term per row. -/
theorem log_normalized {M n : ℕ} (hM : 0 < M) (hn : bound M*M ≤ n) (hn' : 0 < n)
    (i j : ℤ) :
    (mainTerm n - (14*log 4)/M)*(n : ℝ) ≤ log (productDen n i j) := by
  convert log_finite hM hn hn' i j using 1
  unfold mainTerm
  field_simp
  ring

/-- Uniform lower bound at every rate strictly below 28−10 log 2.
The eventual quantifier precedes both integer corrections. -/
theorem denominator_growth {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i j : ℤ,
      (rate-ε)*(n : ℝ) ≤ log (productDen n i j) := by
  have he := half_pos hε
  obtain ⟨M, hm⟩ := exists_nat_gt (14*log 4 / (ε/2))
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 4)
  have hp : 0 < (M : ℝ) := lt_trans (by positivity) hm
  have hM : 0 < M := Nat.cast_pos.mp hp
  have ht : (14*log 4)/M < ε/2 := by
    rw [div_lt_iff₀ hp, mul_comm (ε/2)]
    exact (div_lt_iff₀ he).mp hm
  have hs := mainTerm_limit.eventually (lt_mem_nhds (show rate-ε/2 < rate by linarith))
  filter_upwards [eventually_ge_atTop (bound M*M), eventually_gt_atTop (0 : ℕ), hs]
    with n hn hn' hv
  intro i j
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hv, ht]) (Nat.cast_nonneg n))
    (log_normalized hM hn hn' i j)

/-- The same bound with the two denominators displayed separately. -/
theorem adjacent_rows {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i j : ℤ,
      (28-10*log 2-ε)*(n : ℝ) ≤
      log (((R 4 n n + (i : ℚ)/gridSize n).den * (R 4 (n+1) n + (j : ℚ)/gridSize n).den : ℕ)
        : ℝ) :=
  denominator_growth hε

end OddZeta.Kernel.Den

/-! ## Exact valuations in the long prime interval (§5)

This gives the two local conclusions in valuation notation, before
and after the integer corrections. The threshold depends only on ε.
-/

namespace OddZeta.Kernel.Den
open Finset Filter

/-- A prime power in a difference of rationals occurs in one denominator. -/
theorem power_in_one {p k : ℕ} (hp : p.Prime) {x y : ℚ} (h : p^k ∣ (x-y).den) :
    p^k ∣ x.den ∨ p^k ∣ y.den := by
  have hl := h.trans (Rat.sub_den_dvd_lcm x y)
  rw [hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero x.den_ne_zero y.den_ne_zero),
    Nat.factorization_lcm x.den_ne_zero y.den_ne_zero, Finsupp.sup_apply,
    le_max_iff] at hl
  rw [hp.pow_dvd_iff_le_factorization x.den_ne_zero,
    hp.pow_dvd_iff_le_factorization y.den_ne_zero]
  exact hl

/-- The grid has valuation five exactly when the low digit carries. -/
theorem grid_valuation {n p : ℕ} [Fact p.Prime] (h : 2 < p) (hs : 2*n < p*p)
    (hd : ¬ p ∣ n) :
    padicValRat p (gridSize n) = if p ≤ 2*(n%p) then 5 else 0 := by
  have ha := Good.nat hd
  have ht := Good.two h
  have hb : (n.centralBinom : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero n)
  have hu := pow_ne_zero 4 ha.ne
  have hv := pow_ne_zero 5 hb
  rw [grid_formula, padicValRat.div (mul_ne_zero hu hv) ht.ne, ht.valuation,
    padicValRat.mul hu hv, padicValRat.pow, padicValRat.pow, ha.valuation,
    padicValRat.of_nat, central_value hs]
  split <;> norm_num

/-- Uniform parameters for every prime in the band, with the high digit
restricted to a finite range by the lower endpoint of the band. -/
theorem band_parameters {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → ε*n < p →
      7 < p ∧ 2*n+2 < p*p ∧ seedBound (n/p) < p ∧ carryBound (n/p) < p := by
  obtain ⟨M,hm⟩ := exists_nat_gt (1/ε)
  have hm' : 0 < (M:ℝ) := lt_trans (by positivity) hm
  have hM : 0 < M := Nat.cast_pos.mp hm'
  have hmul := (div_lt_iff₀ hε).mp hm
  filter_upwards [eventually_ge_atTop (bound M*M)] with n hn
  intro p hp hlo
  have hp' : (n:ℝ) < (p:ℝ)*M := calc
    _ ≤ (M*ε)*(n:ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg n) hmul.le
    _ = (ε*n)*M := by ring
    _ < _ := mul_lt_mul_of_pos_right hlo hm'
  have hs : n < p*M := by exact_mod_cast hp'
  have hb : bound M < p := lt_of_le_of_lt ((Nat.le_div_iff_mul_le hM).mpr hn)
    ((Nat.div_lt_iff_lt_mul hM).mpr hs)
  have hj : n/p < M := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rw [mul_comm]; exact hs)
  have hu := le_sup (f := fun m => max (seedBound m) (carryBound m)) (mem_range.mpr hj)
  unfold bound at hb
  have hq : 2*n+2 < p*p := by
    have h₁ := Nat.mul_le_mul_left 2 (show n+1 ≤ p*M from hs)
    rw [mul_left_comm 2 p M] at h₁
    have h₂ := Nat.mul_lt_mul_of_pos_left (by omega : 2*M < p) hp.pos
    omega
  exact ⟨by omega, hq, by omega, by omega⟩

/-- Both valuation statements for the uncorrected adjacent rows. -/
theorem row_valuations {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → ε*n < p → p ≤ 2*n → ¬ p ∣ n →
      (p ≤ 2*(n%p) → padicValRat p (R 4 (n+1) n - R 4 n n) = -9) ∧
      (2*(n%p) < p → ∀ e : ℕ, e ≤ 1 → padicValRat p (R 4 (n+e) n) = -7) := by
  filter_upwards [band_parameters hε] with n hn
  intro p hp hlo hhi hd
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨h,hs,hb,ht⟩ := hn p hp hlo
  have ha : 0 < n%p := Nat.pos_of_ne_zero (Nat.dvd_iff_mod_eq_zero.not.mp hd)
  constructor
  · intro hc
    exact (carry_good h (by omega : 2*n < p*p) ha hc ht).scaled
  · intro hc e he
    exact (no_carry_good h (by omega : 2*n < p*p) ha hc he hhi hb).scaled

/-- Exact local conclusions for every pair of integer corrections at once. -/
theorem corrected_valuations {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime → ε*n < p → p ≤ 2*n → ¬ p ∣ n →
      (p ≤ 2*(n%p) → ∀ i j : ℤ, padicValRat p (point n 1 j - point n 0 i) = -9 ∧
        (p^9 ∣ (point n 1 j).den ∨ p^9 ∣ (point n 0 i).den)) ∧
      (2*(n%p) < p → ∀ e : ℕ, e ≤ 1 → ∀ i : ℤ,
        padicValRat p (point n e i) = -7 ∧ p^7 ∣ (point n e i).den) := by
  filter_upwards [band_parameters hε] with n hn
  intro p hp hlo hhi hd
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨h,hs,hb,ht⟩ := hn p hp hlo
  have ha : 0 < n%p := Nat.pos_of_ne_zero (Nat.dvd_iff_mod_eq_zero.not.mp hd)
  constructor
  · intro hc i j
    have hu := carried_points h (by omega : 2*n < p*p) ha hc ht i j
    exact ⟨hu.scaled, power_in_one hp hu.denominator⟩
  · intro hc e he i
    have hu := regular_point h (by omega : 2*n < p*p) ha hc he hhi hb i
    exact ⟨hu.scaled, hu.denominator⟩

end OddZeta.Kernel.Den

#lint+ docBlameThm
