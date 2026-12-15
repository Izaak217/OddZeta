module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowSevenLocal

/-! # OddZeta.SingleRowSevenGrowth · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den Filter
open scoped Topology

/-- Product of the two reduced denominators at distinct orders. -/
noncomputable def pairDen (n h e : ℕ) (i j : ℤ) : ℕ :=
  (point n e i).den * (point (n+h) e j).den

/-- The product used in the finite comparison is positive. -/
theorem pairDen_pos (n h e : ℕ) (i j : ℤ) : 0 < pairDen n h e i j :=
  Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)

/-- The complete primorial with fourteen powers, after restoring the
primes excluded below n/M and the short common witness. -/
theorem seven_primorial {n M h e w : ℕ} (hM : 0 < M) (hn : 0 < n)
    (hb : bound M*M ≤ n) (h4 : 4*M*M ≤ n) (hh : h ≤ n) (he : e ≤ 1)
    (hw : (w:ℚ) = clearing 1 n h e * short 1 n h e) (i j : ℤ) :
    primorial (2*n)^14 ∣ pairDen n h e i j * n.centralBinom^5 *
      (clearing 1 n h e * w)^14 * primorial (n/M)^14 := by
  rw [primorial_eq_prod_primesLE]
  apply prime_product (fun _ hp => (Nat.mem_primesLE.mp hp).2)
  intro p hp
  obtain ⟨hhi,hp⟩ := Nat.mem_primesLE.mp hp
  rcases le_or_gt p (n/M) with hlo | hlo
  · exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_primorial_iff.mpr hlo) 14) _
  have hbp := ((Nat.le_div_iff_mul_le hM).mpr hb).trans_lt hlo
  have h4p := ((Nat.le_div_iff_mul_le hM).mpr h4).trans_lt hlo
  have hnp : n < p*M := (Nat.div_lt_iff_lt_mul hM).mp hlo
  have hm : n/p < M := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rwa [mul_comm])
  have hu := le_sup (f := fun m => max (seedBound m) (carryBound m)) (mem_range.mpr hm)
  unfold bound at hbp
  have hq : 2*(n+h) < p*p := by
    have h1 := Nat.mul_lt_mul_of_pos_left hnp (by decide : 0 < 4)
    rw [mul_left_comm] at h1
    exact (by omega : 2*(n+h) ≤ 4*n).trans_lt
      (h1.trans (Nat.mul_lt_mul_of_pos_left h4p hp.pos))
  let _ : Fact p.Prime := ⟨hp⟩
  exact dvd_mul_of_dvd_left (seven_local hn (by omega) hq hhi he (by omega) (by omega) hw i j) _

/-- The arithmetic main term is the one already used for the fixed-order
comparison, with the logarithm of the extra short integer subtracted. -/
theorem seven_log {n M h e w : ℕ} (hM : 0 < M) (hn : 0 < n)
    (hb : bound M*M ≤ n) (h4 : 4*M*M ≤ n) (hh : h ≤ n) (he : e ≤ 1)
    (hw0 : 0 < w) (hw : (w:ℚ) = clearing 1 n h e * short 1 n h e) (i j : ℤ) :
    (mainTerm n - (14*log 4)/M)*n ≤
      log (pairDen n h e i j) + 14*log ((clearing 1 n h e * w : ℕ) : ℝ) := by
  have hx := pairDen_pos n h e i j
  have ht := Nat.centralBinom_pos n
  have hu := primorial_pos (n/M)
  have hc := primorial_pos (2*n)
  have hcl := clearing_pos one_pos hn h e
  have hlo : 0 < primorial (2*n)^14 := by positivity
  have hhi : 0 < pairDen n h e i j * n.centralBinom^5 *
      (clearing 1 n h e * w)^14 * primorial (n/M)^14 := by positivity
  have hm := log_le_log (Nat.cast_pos (α := ℝ) |>.mpr hlo)
    (Nat.cast_le.mpr (Nat.le_of_dvd hhi (seven_primorial hM hn hb h4 hh he hw i j)))
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_pow, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_pow,
    primorial_log, primorial_log, Nat.cast_mul] at hm
  norm_num only [Nat.cast_ofNat] at hm
  have hl : Chebyshev.theta ((n/M : ℕ) : ℝ) ≤ log 4 * ((n : ℝ)/M) :=
    (Chebyshev.theta_le_log4_mul_x (by positivity)).trans
      (mul_le_mul_of_nonneg_left Nat.cast_div_le (log_nonneg (by norm_num)))
  have heq : (mainTerm n - 14*log 4/M)*n =
      14*Chebyshev.theta (2*(n:ℝ)) - 10*n*log 2 - 14*log n - 14*log 4*((n:ℝ)/M) := by
    unfold mainTerm
    field_simp
    ring
  rw [heq]
  linarith only [hm,hl,log_central_le n,log_natCast_nonneg n]

/-- The common lost logarithm is uniformly O(log² n) for the two shifts.
This suffices for the exact limiting constant. -/
theorem seven_loss {n h e : ℕ} (hn : 2 ≤ n) (hl : 1 ≤ log n)
    (hh : 1 ≤ h) (hh' : h ≤ 2) (he : e ≤ 1) :
    ∃ w : ℕ, 0 < w ∧ (w:ℚ) = clearing 1 n h e * short 1 n h e ∧
      log ((clearing 1 n h e * w : ℕ) : ℝ) ≤ 5 * overlapConstant 1 1 * log n^2 := by
  have hnX : (n:ℝ) ≤ 2*n := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hhX : (h:ℝ) ≤ n := by exact_mod_cast hh'.trans hn
  have hhr : 1 ≤ (h:ℝ) := by exact_mod_cast hh
  have he' : (e:ℝ) ≤ 1 * log n := by rw [one_mul]; exact (by exact_mod_cast he : (e:ℝ) ≤ 1).trans hl
  obtain ⟨w,hw,hweq,hu⟩ := short_witness one_pos hn hl zero_le_one hnX hhr hhX he'
  have hc := dyadic_clearing one_pos (by omega : 0 < n) hl zero_le_one hnX hhr hhX he'
  have hcl := clearing_pos one_pos (by omega : 0 < n) h e
  refine ⟨w,hw,hweq,?_⟩
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
  refine (add_le_add hc hu).trans ?_
  rw [← add_mul, ← overlapConstant, mul_comm 5, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (overlap_pos 1 zero_le_one).le
  have ht : log ((n:ℝ)/h) ≤ log n := log_le_log (by positivity) (div_le_self (by positivity) hhr)
  have hh2 : (h:ℝ) ≤ 2 := by exact_mod_cast hh'
  rw [budget, entropy]
  nlinarith only [hl, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg h),
      mul_le_mul_of_nonneg_right hh2 (show 0 ≤ 1 + log n by linarith)]

end OddZeta.SingleRow

#lint+ docBlameThm

