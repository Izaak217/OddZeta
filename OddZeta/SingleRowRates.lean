module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowTail
public import OddZeta.SingleRowWitness
/-! # OddZeta.SingleRowRates · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Filter
open scoped Topology

/-- The predicted denominator rate for s=k+3 and B=A+1. -/
noncomputable def heightRate (k A : ℕ) : ℝ :=
  ((k+3:ℕ):ℝ) * (A+1:ℕ) + Witness.binRate (A+1) + overlapRate (A+1)

/-- The rate of the grid itself. -/
noncomputable def gridRate (A : ℕ) : ℝ := 4*Witness.binRate (A+1) + 2*log 2

/-- The predicted least cleared-error rate. -/
noncomputable def costRate (k A : ℕ) : ℝ :=
  ((k+3:ℕ):ℝ) * (A+1:ℕ) - 3*Witness.binRate (A+1) + overlapRate (A+1) - 2*log 2

/-- Real form of the positive integer grid, free of any integer truncation. -/
noncomputable def grid (A n : ℕ) : ℝ := (base n (A*n):ℝ)/2

/-- Positivity of the grid on positive indices. -/
theorem grid_pos {A n : ℕ} (hA : 0 < A) (hn : 0 < n) : 0 < grid A n :=
  div_pos (Nat.cast_pos.mpr (base_pos n (Nat.mul_pos hA hn))) (by norm_num)

/-- The signed rational grid has the prescribed absolute value. -/
theorem grid_abs (A n : ℕ) : |(Witness.signedGrid A n:ℝ)| = grid A n := by
  rw [signed_grid_eq,signedBase,grid]
  push_cast
  rw [abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos (by norm_num : (0:ℝ)<2)]

/-- The central binomial contribution in the rate. -/
theorem binRate_two : Witness.binRate 2 = 2*log 2 := by norm_num [Witness.binRate]

/-- The exact rate of the grid, including the initial factor An and
the central binomial. -/
theorem grid_limit {A : ℕ} (hA : 0 < A) :
    Tendsto (fun n : ℕ => log (grid A n)/n) atTop (𝓝 (gridRate A)) := by
  have hl : Tendsto (fun n : ℕ => log n/n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hh := Witness.scale_limit (a:=fun n => log n) hl hA
  have hb := Witness.bin_limit (by omega : 2 ≤ A+1)
  have hc := Witness.bin_limit (by decide : 2 ≤ 2)
  have ht : Tendsto (fun n : ℕ => log 2/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu := ((((hh.add hb).const_mul 4).add hc).sub ht)
  rw [mul_zero,zero_add,binRate_two,sub_zero] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hb' := Nat.choose_pos (show n ≤ (A+1)*n by rw [Nat.succ_mul]; omega)
  have hc' := Nat.choose_pos (show n ≤ 2*n by omega)
  have hy := Nat.mul_pos hA hn
  have hw := base_pos n hy
  rw [grid,log_div (Nat.cast_ne_zero.mpr hw.ne') (by norm_num),
    base,← two_mul,show n+A*n=(A+1)*n by rw [Nat.succ_mul]; omega,
    Nat.cast_mul ((2*n).choose n),Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow,
    Nat.cast_mul (A*n),log_mul (by positivity) (by positivity)]
  push_cast
  ring

/-- The fixed-displacement denominator estimate on the whole complement
of a bounded exceptional set, simultaneously for every integer correction. -/
theorem single_height {k A : ℕ} (hk : 0 < k) (hA : 0 < A) (e : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ T : ℝ, ∀ᶠ X : ℕ in atTop, ∃ I : Finset ℕ,
      (I.card:ℝ) ≤ T ∧ ∀ n ∈ Ico X (2*X), n ∉ I → ∀ a : ℤ,
      |log (corrected k A e n a).den / n - heightRate k A| < ε := by
  let δ := min (ε/2) 1
  have hδ : 0 < δ := lt_min (by positivity) one_pos
  have he : δ ≤ ε/2 := min_le_left _ _
  have h1 : δ ≤ 1 := min_le_right _ _
  obtain ⟨T,_,ht⟩ := individual_rows hk hA (show (0:ℝ) ≤ 1 by norm_num)
  have hl : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hw : Tendsto (fun n : ℕ => log (center (k+3) (A+1) n)/n)
    atTop (𝓝 (heightRate k A)) := center_limit (by omega) _
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hw (ε/2) (by positivity))
  refine ⟨T*(1/δ)^3*(1+log (1/δ)),?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_ge_atTop N,ht,
    hl.eventually (eventually_ge_atTop (e:ℝ))] with X hx hn htail he'
  have hdX : 0 < δ*X := by positivity
  have hbad := htail e (by linarith) (δ*X) hdX
    (mul_le_of_le_one_left (Nat.cast_nonneg _) h1)
  rw [show (X:ℝ)/(δ*X)=1/δ by field_simp] at hbad
  refine ⟨_,hbad,?_⟩
  intro n hmem hg a
  have hXn := (mem_Ico.mp hmem).1
  have hn' := hx.trans_le hXn
  have hs := hN n (hn.trans hXn)
  rw [Real.dist_eq] at hs
  have hh : deviation k A e n a < δ*X :=
    lt_of_not_ge fun h => hg ((mem_badRows hA hx).mpr ⟨hmem,a,h⟩)
  have hmid : |log (corrected k A e n a).den / n - log (center (k+3) (A+1) n)/n| < ε/2 := by
    rw [← sub_div,abs_div,abs_of_pos (show (0:ℝ)<n by positivity),div_lt_iff₀ (Nat.cast_pos.mpr hn')]
    rw [deviation_eq] at hh
    exact hh.trans_le (mul_le_mul he (Nat.cast_le.mpr hXn) (by positivity) (by positivity))
  exact (abs_sub_le _ (log (center (k+3) (A+1) n)/n) _).trans_lt (by linarith only [hs,hmid])

end OddZeta.SingleRow

#lint+ docBlameThm

