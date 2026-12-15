module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowSmooth
public import OddZeta.CoefficientBounds
/-! # OddZeta.SingleRowSeed · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den PowerSeries

/-- All primes that can prevent a nonzero rational from being a unit. -/
def obstruct (x : ℚ) : Finset ℕ := x.num.natAbs.primeFactors ∪ x.den.primeFactors

/-- Primes outside the actual numerator and denominator support suffice.
This avoids imposing any pointwise size restriction on smaller seeds. -/
theorem good_outside {p : ℕ} [hp : Fact p.Prime] {x : ℚ} (hx : x ≠ 0)
    (h : p ∉ obstruct x) : Good p x := by
  have ha : Good p x.num := by
    refine ⟨_, Red.int _, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).not.mpr ?_⟩
    rw [Int.natCast_dvd]
    exact fun hd => h (mem_union_left _ (Nat.mem_primeFactors.mpr
      ⟨hp.out,hd,(Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hx)).ne'⟩))
  have hd : ¬p ∣ x.den := fun hd => h (mem_union_right _
    (Nat.mem_primeFactors.mpr ⟨hp.out,hd,x.den_ne_zero⟩))
  simpa only [Rat.num_div_den] using ha.div (Good.nat hd)

/-- Bound the weight of a rational support from an archimedean bound
and any integral clearing, without finding the reduced numerator. -/
theorem obstruct_mass {x : ℚ} {d : ℕ} {B : ℝ} (hx : 0 < x) (hd : 0 < d)
    (h : (d:ℚ)*x ∈ whole) (hb : (x:ℝ) ≤ B) :
    mass (obstruct x) ≤ log B + 2*log d := by
  have hh : (x.den:ℝ) ≤ d := Nat.cast_le.mpr (Nat.le_of_dvd hd (den_whole hd h))
  have hx' : 0 < (x:ℝ) := by exact_mod_cast hx
  have hB : 0 < B := hx'.trans_le hb
  have hn : (x.num.natAbs:ℝ) = (x:ℝ)*x.den := by
    rw [Nat.cast_natAbs,abs_of_pos (Rat.num_pos.mpr hx)]
    have ht : (x.num:ℚ) = x * x.den :=
      (div_eq_iff (by exact_mod_cast x.den_ne_zero : (x.den:ℚ) ≠ 0)).mp (Rat.num_div_den x)
    exact_mod_cast ht
  have h1 := mass_divisors (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hx.ne'))
    (S:=x.num.natAbs.primeFactors) (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (fun _ hp => (Nat.mem_primeFactors.mp hp).2.1)
  have h2 := mass_divisors x.den_pos (S:=x.den.primeFactors)
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) (fun _ hp => (Nat.mem_primeFactors.mp hp).2.1)
  rw [hn,log_mul hx'.ne' (Nat.cast_ne_zero.mpr x.den_ne_zero)] at h1
  refine (mass_union_le (E:=obstruct x) (F:=x.num.natAbs.primeFactors)
    (S:=x.den.primeFactors) (by exact fun _ h => h)).trans ?_
  linarith only [h1,h2,log_le_log hx' hb,log_le_log (Nat.cast_pos.mpr x.den_pos) hh]

/-- The smaller regular row is bounded in the ordinary absolute value
uniformly in its positive index. -/
theorem regular_size (m : ℕ) : (Kernel.Den.seed m:ℝ) ≤ 4*zetaReal 7 := by
  have hp := zetaReal_pos (by decide : 1 < 7)
  have ht := J_seven_bound (n:=m) (u:=m+1) (by omega) (by omega)
  have hj := J_pos 4 m (by omega : 0 < m+1)
  have he : J 4 (m+1) m = (Z m:ℝ)*(zetaReal 7 - (Kernel.Den.seed m:ℝ)) :=
    rectangle 4 m (by omega)
  have hz : (1:ℝ)/2 ≤ |(Z m:ℝ)| := by
    have hc : (1:ℝ) ≤ m.centralBinom := by exact_mod_cast Nat.centralBinom_pos m
    rw [Z]
    push_cast
    rw [abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg
      (Nat.cast_nonneg _),abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  have hu := mul_le_mul_of_nonneg_right hz
    (abs_nonneg (zetaReal 7 - (Kernel.Den.seed m:ℝ)))
  rw [← abs_mul,← he,abs_of_pos hj] at hu
  linarith [neg_le_abs (zetaReal 7 - (Kernel.Den.seed m:ℝ))]

/-- A single lcm clears all the factors before taking the fourth coefficient. -/
theorem carried_clear (m : ℕ) :
    (((2*m+1).lcmUpto^4:ℕ):ℚ) * carrySeed m ∈ whole := by
  have h : Over whole (rescale ((2*m+1).lcmUpto:ℚ) (band 1 (m+1) (m+1))) := by
    rw [band,map_prod]
    refine Over.prod fun i hi => ?_
    rw [map_pow]
    apply Over.pow
    apply Over.rescale_geom
    rw [mul_one_div]
    exact quotient_whole (by omega) (dvd_upto (by omega) (by have := mem_range.mp hi; omega))
  rw [Nat.cast_pow,carrySeed,← coeff_rescale]
  exact h 4

/-- The normalized coefficient is polynomially bounded by a coefficient-ratio
estimate, uniformly in the smaller index. -/
theorem carried_size (m : ℕ) : (carrySeed m:ℝ) ≤ (4*((m:ℝ)+1))^4 := by
  have he : F m (m+1) = C ((Den.factor m (m+1))^4) * band 1 (m+1) (m+1) := by
    simpa only [rescale_one, RingHom.id_apply] using F_rescale 1 m (by omega : 0<m+1)
  have hz : coeff 0 (band 1 (m+1) (m+1)) = 1 := by
    rw [coeff_zero_eq_constantCoeff,band,map_prod]
    apply prod_eq_one
    intro i _
    rw [map_pow,← coeff_zero_eq_constantCoeff,geom,coeff_mk,pow_zero,one_pow]
  have h := Kernel.Entropy.upper_bound m 4 (by omega : 0 < m+1)
  rw [he,coeff_C_mul,coeff_C_mul,hz,mul_one,mul_comm _ ((Den.factor m (m+1)) ^ 4)] at h
  have hp : 0 < (Den.factor m (m+1))^4 := by
    have hc := Nat.choose_pos (show m ≤ m+1+m by omega)
    unfold Den.factor
    positivity
  have ht : carrySeed m ≤ (4*((m:ℚ)+1))^4 := (mul_le_mul_iff_right₀ hp).mp h
  exact_mod_cast ht

end OddZeta.SingleRow

#lint+ docBlameThm

