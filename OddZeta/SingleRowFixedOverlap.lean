module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowFixedHeight
public import OddZeta.SingleRowOverlap
/-! # OddZeta.SingleRowFixedOverlap · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

/-- For fixed delay the logarithm of the full multiplier obeys the
entropy estimate without an additive logarithm squared. -/
theorem fixed_multiplier {A n h e : ℕ} {X : ℝ} (hA : 0<A) (hn : 0<n)
    (hX : 1≤log X) (hnX : (n:ℝ)≤2*X) (hh : 1≤(h:ℝ)) (hhX : (h:ℝ)≤X) :
    log (clearing A n h e) ≤ (log 2 + 40 * cost (envelope A e)) * entropy X h := by
  have he : (e:ℝ)≤e*log X := le_mul_of_one_le_right (by positivity) hX
  obtain ⟨hd,hm,_,hend⟩ := dyadic_span (A:=A) hX (by positivity) hnX hh hhX he
  refine fixed_clearing hX hA hn hh hhX hd hm ?_ hend
  rw [span,envelope]
  push_cast
  have h₁ := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) e) hh
  have h₂ : 0≤((A:ℝ)+1)*h := by positivity
  linarith only [h₁,h₂]

/-- The crude real bound contributes only logarithmic terms to the height. -/
theorem fixed_polynomial {A n h e : ℕ} {X C : ℝ}
    (hX : 1 ≤ log X) (hC : 0 ≤ C) (hn : (n : ℝ) ≤ 2*X)
    (hh : 1 ≤ (h : ℝ)) (hhX : (h : ℝ) ≤ X) (he : (e : ℝ) ≤ C * log X) :
    log ((13 * (A+1) * (n + A*n + e + A+1)^2 : ℕ) : ℝ)
      ≤ (log 13 + 3 * (1 + log (envelope A C))) * entropy X h := by
  obtain ⟨hd,_,_,hend⟩ := dyadic_span (A:=A) hX hC hn hh hhX he
  have h1 : A+1 ≤ (A+1)*h :=
    Nat.le_mul_of_pos_right _ (by exact_mod_cast hh)
  have hup : ((n + A*n + e + A+1 : ℕ) : ℝ) ≤ envelope A C * X := by
    refine le_trans ?_ hend
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (by unfold span; omega)
  have ha : ((A+1 : ℕ) : ℝ) ≤ envelope A C * X :=
    (Nat.cast_le.mpr (by omega : A+1 ≤ n+A*n+e+A+1)).trans hup
  have hb := fixed_log hX hh hhX hd (by positivity) hup
  have hc := fixed_log hX hh hhX hd (by positivity) ha
  have ht := mul_le_mul_of_nonneg_left (fixed_lower hX hh hhX).2
    (log_nonneg (show (1:ℝ) ≤ 13 by norm_num))
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [hb,hc,ht]

/-- A positive integer on the original short-difference line, with no
reduction or cofactor choices. Its size is bounded at the required scale. -/
theorem fixed_witness {A n h e : ℕ} {X : ℝ} (hA : 0 < A) (hn : 2 ≤ n)
    (hX : 1 ≤ log X) (hnX : (n : ℝ) ≤ 2*X)
    (hh : 1 ≤ (h : ℝ)) (hhX : (h : ℝ) ≤ X) :
    ∃ w : ℕ, 0 < w ∧ (w : ℚ) = clearing A n h e * short A n h e ∧
      log w ≤ heightConstant A e * entropy X h := by
  have hn' : 0 < n := by omega
  have hh' : 0 < h := by exact_mod_cast hh
  have hQ := clearing_pos hA hn' h e
  have hS := (short_bounds hA hn hh' e).1
  obtain ⟨z,hz⟩ := clear_short hA hn' h e
  change (z : ℚ) = _ at hz
  have hp : 0 < z := by
    have h : (0:ℚ) < z := by rw [hz]; positivity
    exact_mod_cast h
  let w := z.toNat
  have hw : (w:ℚ) = clearing A n h e * short A n h e := by
    rw [← hz, ← Int.cast_natCast, show (w:ℤ) = z from Int.toNat_of_nonneg hp.le]
  have hw0 : 0 < w := by unfold w; omega
  refine ⟨w,hw0,hw,?_⟩
  have hu : w ≤ clearing A n h e * (13*(A+1)*(n+A*n+e+A+1)^2) := by
    have h := mul_le_mul_of_nonneg_left (short_upper hA hn hh' e)
      (show (0:ℚ) ≤ clearing A n h e by positivity)
    rw [← hw] at h
    exact_mod_cast h
  refine (log_le_log (by positivity : (0:ℝ) < w) (Nat.cast_le.mpr hu)).trans ?_
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity), heightConstant, add_mul]
  exact add_le_add (fixed_multiplier (e:=e) hA hn' hX hnX hh hhX)
    (fixed_polynomial hX (by positivity) hnX hh hhX
      (le_mul_of_one_le_right (by positivity) hX : (e:ℝ)≤e*log X))

/-- The reduced numerator has exactly the required short-height upper bound. -/
theorem short_height_fixed {A n h e : ℕ} {X : ℝ} (hA : 0 < A) (hn : 2 ≤ n)
    (hX : 1 ≤ log X) (hnX : (n : ℝ) ≤ 2*X)
    (hh : 1 ≤ (h : ℝ)) (hhX : (h : ℝ) ≤ X) :
    log (short A n h e).num.natAbs ≤ heightConstant A e * entropy X h := by
  obtain ⟨w,hw,heq,hu⟩ := fixed_witness (e:=e) hA hn hX hnX hh hhX
  have hd := num_dvd (clearing_pos hA (by omega) h e) heq
  have hpos := Nat.pos_of_dvd_of_pos hd hw
  exact (log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_of_dvd hw hd))).trans hu


/-- True two-row missing-prime loss on an arbitrary retained set.
All that is needed from each prime is its two separate single-row tests. -/
theorem intersection_fixed {A n h e k : ℕ} {X : ℝ} (hA : 0 < A) (hn : 2 ≤ n)
    (hX : 1 ≤ log X) (hnX : (n : ℝ) ≤ 2*X)
    (hh : 1 ≤ (h : ℝ)) (hhX : (h : ℝ) ≤ X)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Missing p k A e n ∧ Missing p k A e (n+h)) :
    mass S ≤ overlapConstant A e * entropy X h := by
  obtain ⟨w,hw,heq,hu⟩ := fixed_witness (e:=e) hA hn hX hnX hh hhX
  have hn' : 0 < n := by omega
  have hd := clearing_pos hA hn' h e
  have ht := mass_divisors (mul_pos hd hw) (S := S) (fun p hp => (hS p hp).1.prime)
    (fun p hp => missing_dvd hA hn' (hS p hp).1 (hS p hp).2 heq)
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at ht
  rw [overlapConstant, add_mul]
  exact ht.trans (add_le_add (fixed_multiplier (e:=e) hA hn' hX hnX hh hhX) hu)

end OddZeta.SingleRow

#lint+ docBlameThm

