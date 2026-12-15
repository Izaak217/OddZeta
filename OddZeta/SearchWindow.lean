module

import Batteries.Tactic.Lint
public import OddZeta.SearchLocal
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchWindow · v0.3.1

Exact division after retaining only eleven local digits of each corner rational.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

open Kernel.Den

/-- Invertible congruences give the same canonical answer after reducing the data. -/
theorem solve_congr {a b c d M : ℤ} (hb : IsCoprime b M)
    (ha : a ≡ c [ZMOD M]) (hd : b ≡ d [ZMOD M]) : solve a b M = solve c d M := by
  have hd' : IsCoprime d M := by
    obtain ⟨u,v,h⟩ := hb
    obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp hd
    exact ⟨u,v-u*t, by linear_combination h + u * ht⟩
  have hs : solve a b M * b ≡ solve c d M * b [ZMOD M] :=
    (Int.modEq_iff_dvd.mpr (solve_spec a hb)).trans
      (ha.trans ((Int.modEq_iff_dvd.mpr (solve_spec c hd')).symm.trans
        (hd.symm.mul_left _)))
  have h : solve a b M ≡ solve c d M [ZMOD M] := by
    rw [Int.modEq_iff_dvd]
    apply hb.symm.dvd_of_dvd_mul_right
    rw [sub_mul]
    exact Int.modEq_iff_dvd.mp hs
  simpa only [Int.ModEq, solve, Int.emod_emod] using h

/-- Cancel the common p-power before inverting the truncated denominator.
Only the last eleven base-p digits of numerator and denominator are used. -/
def window (p k : ℕ) (a : ℤ) (b : ℕ) : ℤ :=
  let q := b.gcd (p^k)
  solve (((p^k / q:ℕ):ℤ) * a) (b / q:ℕ) ((p:ℤ)^2)

/-- The input interface for one precomputed corner rational. -/
def windowResidue (p k : ℕ) (x : ℚ) : ℤ :=
  window p k (x.num % ((p:ℤ)^11)) (x.den % (p^11))

/-- Multiplication of a reduced fraction by a natural number removes the
gcd with its denominator, and no larger factor. -/
theorem scaled_den (u : ℕ) (x : ℚ) :
    ((u:ℚ)*x).den = x.den / x.den.gcd u := by
  have h : (u:ℚ)*x = mkRat ((u:ℤ)*x.num) x.den := by
    rw [Rat.mkRat_eq_div, Int.cast_mul, Int.cast_natCast, mul_div_assoc, Rat.num_div_den]
  rw [h, Rat.den_mkRat, ite_eq_right x.den_ne_zero, Int.natAbs_mul, Int.natAbs_natCast,
    Nat.gcd_comm x.den (u*x.num.natAbs), mul_comm u, x.reduced.gcd_mul_left_cancel,
    Nat.gcd_comm]

/-- The corresponding reduced numerator is determined by exact division. -/
theorem scaled_num (u : ℕ) (x : ℚ) :
    ((u:ℚ)*x).num = ((u / x.den.gcd u:ℕ):ℤ)*x.num := by
  let g := x.den.gcd u
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ x.den_pos
  have hq : (g:ℚ) ≠ 0 := by positivity
  have h := (div_eq_iff (by exact_mod_cast ((u:ℚ)*x).den_ne_zero :
    (((u:ℚ)*x).den:ℚ) ≠ 0)).mp (Rat.num_div_den ((u:ℚ)*x))
  rw [scaled_den] at h
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul, Int.cast_natCast, h]
  apply mul_left_cancel₀ hq
  have h₁ : (g:ℚ)*((x.den / g:ℕ):ℚ) = x.den := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left x.den u)
  have h₂ : (g:ℚ)*((u / g:ℕ):ℚ) = u := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_right x.den u)
  have h₃ := (div_eq_iff (by exact_mod_cast x.den_ne_zero : (x.den:ℚ) ≠ 0)).mp
    (Rat.num_div_den x)
  change (g:ℚ) * ((u:ℚ) * x * ((x.den / g:ℕ):ℚ)) = _
  linear_combination (u:ℚ)*x*h₁ - (x.num:ℚ)*h₂ - (u:ℚ)*h₃

/-- Reduction retains the exact quotient modulo the smaller power after
cancelling a factor of order at most nine. -/
theorem window_den {p k d : ℕ} (hk : k ≤ 9) (hd : 0 < d) :
    d / d.gcd (p^k) ≡ (d % p^11) / d.gcd (p^k) [MOD p^2] := by
  let q := d.gcd (p^k)
  have hq : 0 < q := Nat.gcd_pos_of_pos_left _ hd
  have h₁ : q ∣ p^k := Nat.gcd_dvd_right _ _
  have h₂ : q * p^2 ∣ p^11 := by
    refine (Nat.mul_dvd_mul_right h₁ _).trans ?_
    rw [← pow_add]
    exact pow_dvd_pow _ (by omega)
  have ht := (Nat.mod_modEq d (p^11)).symm
  have h₃ : q ∣ d := Nat.gcd_dvd_left _ _
  have h₄ : q ∣ d % p^11 := (ht.dvd_iff ((dvd_mul_right q _).trans h₂)).mp h₃
  apply Nat.ModEq.mul_left_cancel' hq.ne'
  rw [Nat.mul_div_cancel' h₃, Nat.mul_div_cancel' h₄]
  exact ht.of_dvd h₂

/-- The reduced data suffice whenever the scaled corner is p-integral.
This includes bad primes where the target does not obey the signal. -/
theorem window_spec {p k : ℕ} [Fact p.Prime] (hk : k ≤ 9) {x : ℚ}
    (hx : Agree p ((p:ℚ)^k*x) ((p:ℚ)^k*x)) :
    windowResidue p k x = residue p ((p:ℚ)^k*x) := by
  have hc := denominator_coprime hx
  have hg := ((Nat.mod_modEq x.den (p^11)).of_dvd
    (pow_dvd_pow p (show k ≤ 11 by omega))).gcd_eq
  have hn : x.num ≡ x.num % (p:ℤ)^11 [ZMOD (p:ℤ)^2] :=
    (Int.mod_modEq _ _).symm.of_dvd (pow_dvd_pow _ (by decide))
  have hd := Int.natCast_modEq_iff.mpr (window_den (p := p) hk x.den_pos)
  rw [Nat.cast_pow] at hd
  rw [← Nat.cast_pow, scaled_den] at hc
  rw [windowResidue, window, hg, residue, ← Nat.cast_pow (α := ℚ), scaled_num, scaled_den]
  exact (solve_congr hc.pow_right (hn.mul_left _) hd).symm

end OddZeta.Search

#lint+ docBlameThm
