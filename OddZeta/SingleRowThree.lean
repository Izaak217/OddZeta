module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowSevenGrowth

/-! # OddZeta.SingleRowThree · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den Filter
open scoped Topology

/-- For every pair of orders at distance one or two the product of
the two corrected denominators has the fixed-order lower exponent.
Uniformity covers both permitted delays and every pair of corrections. -/
theorem seven_pair_growth {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ h e : ℕ, 1 ≤ h → h ≤ 2 → e ≤ 1 → ∀ i j : ℤ,
      (rate-ε)*n ≤ log (pairDen n h e i j) := by
  have he : 0 < ε / 3 := by positivity
  obtain ⟨M,hm⟩ := exists_nat_gt (14*log 4 / (ε/3))
  have hlog := Real.log_pos (by norm_num : (1:ℝ) < 4)
  have hp : 0 < (M:ℝ) := lt_trans (by positivity) hm
  have hM := Nat.cast_pos.mp hp
  have ht : 14*log 4/M < ε/3 := by
    rw [div_lt_iff₀ hp, mul_comm (ε/3)]
    exact (div_lt_iff₀ he).mp hm
  have hs := mainTerm_limit.eventually (lt_mem_nhds (show rate-ε/3 < rate by linarith))
  have hlg : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let K := 14 * (5 * overlapConstant 1 1) / (ε/3)
  filter_upwards [eventually_ge_atTop (bound M*M), eventually_ge_atTop (4*M*M),
      eventually_ge_atTop (2:ℕ), hs, hlg.eventually (eventually_ge_atTop 1),
      hlg.eventually (eventually_ge_atTop (K * (3:ℕ).factorial))]
      with n hb h4 hn hv hl hbig
  intro h e hh hh' he' i j
  obtain ⟨w,hw,hweq,hu⟩ := seven_loss hn hl hh hh' he'
  have hf := seven_log hM (by omega) hb h4 (hh'.trans hn) he' hw hweq i j
  have hq := log_power (show (1:ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n)) 2 hbig
  unfold K at hq
  rw [div_mul_eq_mul_div, div_le_iff₀ he] at hq
  have hn0 : (0:ℝ) ≤ n := by positivity
  linarith only [hf,hu,hq,mul_le_mul_of_nonneg_right ht.le hn0,
    mul_le_mul_of_nonneg_right hv.le hn0]

/-- In a triple the pairwise lower bound forces a single large denominator
for all corrections on at least one of the selected two rows. -/
theorem strong_row {n h e : ℕ} {L : ℝ}
    (hh : ∀ i j : ℤ, L ≤ log (pairDen n h e i j)) :
    ∃ r ∈ ({n,n+h}:Finset ℕ), ∀ m : ℤ, L / 2 ≤ log (point r e m).den := by
  by_cases ht : ∀ m : ℤ, L / 2 ≤ log (point n e m).den
  · exact ⟨n,by simp,ht⟩
  push Not at ht
  obtain ⟨i,hi⟩ := ht
  refine ⟨n+h,by simp,fun j => ?_⟩
  have h1 := (point n e i).den_pos
  have h2 := (point (n+h) e j).den_pos
  have hf := hh i j
  rw [pairDen,Nat.cast_mul,log_mul (by positivity) (by positivity)] at hf
  linarith

/-- The fixed-delay triple corollary at s=7. One order in each late triple
works simultaneously for every integer correction. No geometric input,
subspace theorem, local order estimate or height asymptotic is assumed. -/
theorem three_consecutive_seven {e : ℕ} (he : e ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ r : ℕ, n ≤ r ∧ r ≤ n+2 ∧ ∀ m : ℤ,
      exp ((14 - 15*log 2 - ε)*n) ≤ defect r e m := by
  let η := min ε (primitiveRate/2)
  have hη : 0 < η := lt_min hε (half_pos primitiveRate_pos)
  have hη' : η ≤ ε := min_le_left _ _
  have hηr : 0 ≤ primitiveRate - η := by
    have h : η ≤ primitiveRate/2 := min_le_right _ _
    linarith [primitiveRate_pos]
  obtain ⟨δ,hδ,hs⟩ := three_grid_errors he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (seven_pair_growth (half_pos hη))
  obtain ⟨T,hT⟩ := eventually_atTop.mp (primitive_scale hη)
  obtain ⟨U,hU⟩ := exists_nat_gt (1/δ)
  obtain ⟨V,hV⟩ := exists_nat_gt (4*rate/η)
  filter_upwards [hs,eventually_ge_atTop N,eventually_ge_atTop T,
      eventually_ge_atTop U,eventually_ge_atTop V,eventually_gt_atTop (0:ℕ)]
    with n htr hn ht hu hv hn0
  obtain ⟨i,j,hni,hij,hj,hgood⟩ := htr
  have hp := hN i (hn.trans hni) (j-i) e (by omega) (by omega) he
  obtain ⟨r,hr,hd⟩ := strong_row hp
  rw [Nat.add_sub_of_le hij.le] at hr
  have hrij : i ≤ r ∧ r ≤ j := by
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl | rfl <;> omega
  have hnr := hni.trans hrij.1
  have hr0 := hn0.trans_le hnr
  have hr' : (0:ℝ) < r := by positivity
  have hi : (i:ℝ) ≤ r := by exact_mod_cast hrij.1
  have hrj : (r:ℝ) ≤ i+2 := by exact_mod_cast (by omega : r ≤ i+2)
  have hvi : 4 * rate / η < i := hV.trans_le (Nat.cast_le.mpr (hv.trans hni))
  have hrate : 0 < rate := by unfold rate; linarith [Real.log_two_lt_d9]
  have hscale : (rate-η)*r ≤ (rate-η/2)*i := by
    linarith only [(div_lt_iff₀ hη).mp hvi,mul_le_mul_of_nonneg_left hrj hrate.le,
      mul_le_mul_of_nonneg_left hi hη.le]
  have hud : 1/δ < r := hU.trans_le (Nat.cast_le.mpr (hu.trans hnr))
  have hmin : 1/(r:ℝ)^2 ≤ δ := by
    refine (one_div_le_one_div_of_le hr' (le_self_pow₀ (Nat.one_le_cast.mpr hr0)
      (by decide : 2 ≠ 0))).trans ?_
    rw [div_le_iff₀ hr',mul_comm]
    exact ((div_lt_iff₀ hδ).mp hud).le
  refine ⟨r,hnr,hrij.2.trans hj,fun m => ?_⟩
  have hleft : exp ((primitiveRate-ε)*n) ≤ exp ((primitiveRate-η)*r) :=
    exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (sub_le_sub_left hη' _) (Nat.cast_nonneg n)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnr) hηr))
  refine hleft.trans (gap_one hr0 m _ (exp_pos _) ?_ ?_)
  · exact (hT r (ht.trans hnr)).trans
      ((div_le_div_of_nonneg_right hscale (by norm_num : (0:ℝ) ≤ 2)).trans (hd m))
  · rw [phase_distance hr0]
    exact hmin.trans (hgood r hr m)

end OddZeta.SingleRow

#lint+ docBlameThm

