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
/-! # OddZeta.SingleRowWeight · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den

/-- A joint multiple bounds an absolute valuation difference pointwise. -/
theorem gap_le {q W z : ℕ} (hz : 0 < z) (hq : q ∣ z) (hw : W ∣ z) (p : ℕ) :
    gap q W p ≤ z.factorization p := by
  have h1 : (q.factorization p : ℝ) ≤ z.factorization p :=
    Nat.cast_le.mpr (((Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos hq hz).ne'
      hz.ne').mpr hq) p)
  have h2 : (W.factorization p : ℝ) ≤ z.factorization p :=
    Nat.cast_le.mpr (((Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos hw hz).ne'
      hz.ne').mpr hw) p)
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (by positivity)).trans h1,
    (sub_le_self _ (by positivity)).trans h2⟩

/-- Outside the square-root range only one power of p occurs in the lcm. -/
theorem smooth_cap {n p : ℕ} (hp : p.Prime) (hb : 60 < p) (hs : 2*n < p*p) :
    (smooth n).factorization p ≤ 9 ∧ (2*n < p → (smooth n).factorization p = 0) := by
  have ht : p.log (2*n) < 2 := Nat.log_lt_of_lt_pow' (by decide) (by rwa [sq])
  rw [smooth,Nat.factorization_mul (by decide) (pow_ne_zero _ (Nat.lcmUpto_ne_zero _)),
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd
      (Nat.not_dvd_of_pos_of_lt (by decide) hb),Nat.factorization_pow,Finsupp.smul_apply,
    smul_eq_mul,Nat.factorization_lcmUpto _ hp]
  exact ⟨by omega,fun h => by rw [Nat.log_of_lt h]⟩

/-- A finite set can charge at most the logarithm of any integer plus
its own prime mass minus the full support mass. The estimate counts the
extra powers on their entire support only once. -/
theorem order_weight {z : ℕ} (hz : 0 < z) (S : Finset ℕ) :
    (∑ p ∈ S, (z.factorization p : ℝ) * log p) + mass (z.primeFactors \ S) ≤ log z := by
  have h : z.primeFactors ⊆ S ∪ (z.primeFactors \ S) := by
    intro p hp
    by_cases h : p ∈ S
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hp,h⟩)
  rw [log_factorization hz h,sum_union disjoint_sdiff]
  apply add_le_add le_rfl
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp',hd,hz'⟩ := Nat.mem_primeFactors.mp (mem_sdiff.mp hp).1
  exact le_mul_of_one_le_left (log_natCast_nonneg p)
    (by exact_mod_cast (hp'.dvd_iff_one_le_factorization hz').mp hd)

/-- Charging all repeated prime powers to psi minus theta leaves a
first-order charge equal to the mass of the discarded set. -/
theorem lcm_weight (m : ℕ) (S : Finset ℕ) :
    (∑ p ∈ S, (m.lcmUpto.factorization p : ℝ) * log p) ≤
      mass S + (Chebyshev.psi m - Chebyshev.theta m) := by
  have hs : m.lcmUpto.primeFactors ⊆ S ∪ (m.lcmUpto.primeFactors \ S) := by
    intro p hp
    by_cases h : p ∈ S
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hp,h⟩)
  have hm : Chebyshev.theta m = mass m.lcmUpto.primeFactors := by
    rw [Nat.primeFactors_lcmUpto,Chebyshev.theta_eq_sum_primesLE_log]; rfl
  rw [hm,Chebyshev.psi_eq_log_lcmUpto]
  linarith only [mass_union_le hs,order_weight (Nat.lcmUpto_pos m) S]

/-- A uniform discarded-order budget for all integer corrections. -/
theorem discard_weight {n e : ℕ} (hn : 0 < n) (he : e ≤ 1) (a : ℤ) (S : Finset ℕ) :
    (∑ p ∈ S, gap (point n e a).den (center 7 2 n) p * log p) ≤
      log 60 + 9 * (mass S + (Chebyshev.psi (2*n) - Chebyshev.theta (2*n))) := by
  have h1 := order_weight (show 0 < (60:ℕ) by decide) S
  have h2 := lcm_weight (2*n) S
  push_cast at h1 h2
  calc
    _ ≤ ∑ p ∈ S, ((Nat.factorization 60 p : ℝ) * log p +
        9 * (((2*n).lcmUpto.factorization p : ℝ) * log p)) := by
      refine sum_le_sum fun p _ => ?_
      refine (mul_le_mul_of_nonneg_right (gap_le (smooth_pos n) (point_smooth hn he a)
        (center_smooth n) p) (log_natCast_nonneg p)).trans_eq ?_
      rw [smooth,Nat.factorization_mul (by decide) (pow_ne_zero _ (Nat.lcmUpto_ne_zero _)),
        Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
      push_cast
      ring
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum]
      exact add_le_add ((le_add_of_nonneg_right (mass_nonneg _)).trans h1)
        (mul_le_mul_of_nonneg_left h2 (by norm_num))

end OddZeta.SingleRow

#lint+ docBlameThm

