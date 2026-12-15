module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowHeight
public import OddZeta.SingleRowSign

/-! # OddZeta.SingleRowNumerator · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

/-- Explicit coefficient of the short-height bound, independent of the delay,
the two orders and the dyadic scale. -/
noncomputable def heightConstant (A : ℕ) (C : ℝ) : ℝ :=
  (log 2 + 40 * cost (envelope A C)) + (log 13 + 3 * (1 + log (envelope A C)))

/-- The crude real bound contributes only logarithmic terms to the height. -/
theorem log_polynomial {A n h e : ℕ} {X C : ℝ}
    (hX : 1 ≤ log X) (hC : 0 ≤ C) (hn : (n : ℝ) ≤ 2*X)
    (hh : 1 ≤ (h : ℝ)) (hhX : (h : ℝ) ≤ X) (he : (e : ℝ) ≤ C * log X) :
    log ((13 * (A+1) * (n + A*n + e + A+1)^2 : ℕ) : ℝ)
      ≤ (log 13 + 3 * (1 + log (envelope A C))) * budget X h := by
  have hh' := zero_lt_one.trans_le hh
  obtain ⟨hd,_,_,hend⟩ := dyadic_span (A:=A) hX hC hn hh hhX he
  have h1 : A+1 ≤ (A+1)*h :=
    Nat.le_mul_of_pos_right _ (by exact_mod_cast hh)
  have hup : ((n + A*n + e + A+1 : ℕ) : ℝ) ≤ envelope A C * X := by
    refine le_trans ?_ hend
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (by unfold span; omega)
  have ha : ((A+1 : ℕ) : ℝ) ≤ envelope A C * X :=
    (Nat.cast_le.mpr (by omega : A+1 ≤ n+A*n+e+A+1)).trans hup
  have hb := bounded_log hX hh' hhX hd (by positivity) hup
  have hc := bounded_log hX hh' hhX hd (by positivity) ha
  have ht := mul_le_mul_of_nonneg_left (budget_lower hX hh' hhX).2
    (log_nonneg (show (1:ℝ) ≤ 13 by norm_num))
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [hb,hc,ht]

/-- A positive integer on the original short-difference line, with no
reduction or cofactor choices. Its size is bounded at the required scale. -/
theorem short_witness {A n h e : ℕ} {X C : ℝ} (hA : 0 < A) (hn : 2 ≤ n)
    (hX : 1 ≤ log X) (hC : 0 ≤ C) (hnX : (n : ℝ) ≤ 2*X)
    (hh : 1 ≤ (h : ℝ)) (hhX : (h : ℝ) ≤ X) (he : (e : ℝ) ≤ C * log X) :
    ∃ w : ℕ, 0 < w ∧ (w : ℚ) = clearing A n h e * short A n h e ∧
      log w ≤ heightConstant A C * budget X h := by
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
  exact add_le_add (dyadic_clearing hA hn' hX hC hnX hh hhX he)
    (log_polynomial hX hC hnX hh hhX he)

/-- The reduced numerator divides every integral clearing. -/
theorem num_dvd {x : ℚ} {w d : ℕ} (hd : 0 < d) (h : (w:ℚ) = d * x) :
    x.num.natAbs ∣ w := by
  have he : x = Rat.divInt (w:ℤ) (d:ℤ) := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast, h,
      mul_div_cancel_left₀ _ (by positivity)]
  rw [he]
  have ht := Rat.num_dvd (w:ℤ) (b := (d:ℤ)) (by positivity)
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr ht

/-- The reduced numerator has exactly the required short-height upper bound. -/
theorem short_height {A n h e : ℕ} {X C : ℝ} (hA : 0 < A) (hn : 2 ≤ n)
    (hX : 1 ≤ log X) (hC : 0 ≤ C) (hnX : (n : ℝ) ≤ 2*X)
    (hh : 1 ≤ (h : ℝ)) (hhX : (h : ℝ) ≤ X) (he : (e : ℝ) ≤ C * log X) :
    log (short A n h e).num.natAbs ≤ heightConstant A C * budget X h := by
  obtain ⟨w,hw,heq,hu⟩ := short_witness hA hn hX hC hnX hh hhX he
  have hd := num_dvd (clearing_pos hA (by omega) h e) heq
  have hpos := Nat.pos_of_dvd_of_pos hd hw
  exact (log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_of_dvd hw hd))).trans hu

end OddZeta.SingleRow

#lint+ docBlameThm

