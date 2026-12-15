module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowVolume

/-! # OddZeta.SingleRowCenter · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Filter
open scoped Topology

/-- A one-sided comparison of masses when differences are confined to S. -/
theorem mass_union_le {E F S : Finset ℕ} (h : E ⊆ F ∪ S) :
    mass E ≤ mass F + mass S := by
  refine (mass_mono h).trans ?_
  rw [mass,mass,mass,← sum_union_inter]
  exact le_add_of_nonneg_right (mass_nonneg _)

/-- The removed initial prime segment costs at most log(4)/M after
normalization. The bound includes any primes with repeated powers. -/
theorem commonBin_error {A n M : ℕ} (hA : 0 < A) (hn : 0 < n) (hM : 0 < M)
    (hsize : (A+1)*M*M ≤ n) :
    |mass (commonBin A n).primeFactors/n - mass (cells A n (range M))/n| ≤ log 4/M := by
  let S := (n/M).primesLE
  let E := (commonBin A n).primeFactors
  let F := cells A n (range M)
  have h1 : E ⊆ F ∪ S := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    rcases le_or_gt p (n/M) with h | h
    · exact mem_union_right _ (Nat.mem_primesLE.mpr ⟨h,hpr⟩)
    exact mem_union_left _ ((commonBin_mem hA hM hsize hpr h).mp hp)
  have h2 : F ⊆ E ∪ S := by
    intro p hp
    have hpr := ((mem_cells hA _).mp hp).1
    rcases le_or_gt p (n/M) with h | h
    · exact mem_union_right _ (Nat.mem_primesLE.mpr ⟨h,hpr⟩)
    exact mem_union_left _ ((commonBin_mem hA hM hsize hpr h).mpr hp)
  have hb : mass S ≤ log 4 / M * n := by
    rw [mass, ← Chebyshev.theta_eq_sum_primesLE_log]
    refine (Chebyshev.theta_le_log4_mul_x (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left Nat.cast_div_le (log_nonneg (by norm_num))
  rw [← sub_div,abs_div,abs_of_pos (show 0 < (n:ℝ) by positivity),div_le_iff₀ (Nat.cast_pos.mpr hn)]
  change |mass E - mass F| ≤ _
  exact (abs_sub_le_iff.mpr ⟨by linarith [mass_union_le h1],by linarith [mass_union_le h2]⟩ :
    |mass E - mass F| ≤ mass S).trans hb

/-- The common-prime radical has the prescribed rate on every fixed grid. -/
theorem commonRad_limit {A : ℕ} (hA : 0 < A) :
    Tendsto (fun n : ℕ => mass (commonBin A n).primeFactors / n)
      atTop (𝓝 (overlapRate (A+1))) := by
  rw [overlapRate_eq hA]
  have hs := (termJ_summable hA).tendsto_sum_tsum_nat
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd : 0 < ε/3 := by positivity
  obtain ⟨L,hL⟩ := exists_nat_gt (log 4/(ε/3))
  obtain ⟨M,hM,hML,hpart⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((eventually_ge_atTop L).and (Metric.tendsto_nhds.mp hs _ hd))).exists
  have ht : log 4/M < ε/3 := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hM),mul_comm (ε/3)]
    exact (div_lt_iff₀ hd).mp (hL.trans_le (Nat.cast_le.mpr hML))
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_ge_atTop ((A+1)*M*M),
    Metric.tendsto_nhds.mp (cells_limit hA (range M)) _ hd] with n hn hnM hcell
  have hu := (commonBin_error hA hn hM hnM).trans_lt ht
  rw [← Real.dist_eq] at hu
  have htotal := add_lt_add hu (add_lt_add hcell hpart)
  rw [show ε/3+(ε/3+ε/3) = ε by ring] at htotal
  exact (dist_triangle _ _ _).trans_lt ((add_le_add le_rfl
    (dist_triangle _ _ _)).trans_lt htotal)

/-- The logarithm of the product of the distinct prime divisors is their mass. -/
theorem log_radical (n : ℕ) :
    log (∏ p ∈ n.primeFactors, p : ℕ) = mass n.primeFactors := by
  rw [Nat.cast_prod, log_prod (fun p hp => Nat.cast_ne_zero.mpr
    (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  rfl

/-- The difference between the running lcm and the primorial is o(n),
so the full gcd has the same limiting logarithm as its radical. -/
theorem commonBin_limit {A : ℕ} (hA : 0 < A) :
    Tendsto (fun n : ℕ => log (commonBin A n) / n)
      atTop (𝓝 (overlapRate (A+1))) := by
  have hr := commonRad_limit hA
  have hp := Witness.scale_limit (a := fun n => log (primorial n))
    Nat.tendsto_log_primorial_div_atTop (show 0 < A+1 by omega)
  have hm := Witness.scale_limit (a := fun n => log n.lcmUpto)
    Nat.tendsto_log_lcmUpto_div_atTop (show 0 < A+1 by omega)
  have hu := (hr.add hm).sub hp
  rw [add_sub_cancel_right] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hr hu
  · filter_upwards with n
    have h := (Witness.radical_bounds (commonBin_pos A n) (commonBin_dvd A n)).2
    rw [log_radical] at h
    exact div_le_div_of_nonneg_right h (Nat.cast_nonneg n)
  · filter_upwards with n
    have h := (Witness.radical_bounds (commonBin_pos A n) (commonBin_dvd A n)).1
    rw [log_radical] at h
    rw [← add_div, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [h]) (Nat.cast_nonneg _)

/-- The full unconditional logarithmic limit of the integer center W_n,
including the series for J_B, for every B ≥ 2. -/
theorem center_limit {B : ℕ} (hB : 2 ≤ B) (s : ℕ) :
    Tendsto (fun n : ℕ => log (center s B n) / n) atTop
      (𝓝 ((s:ℝ)*B + Witness.binRate B + overlapRate B)) := by
  cases B with
  | zero => omega
  | succ A => exact Witness.center_of_gcd hB s (commonBin_limit (by omega))

end OddZeta.SingleRow

#lint+ docBlameThm

