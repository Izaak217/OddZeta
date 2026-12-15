module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowIsolated
public import OddZeta.SingleRowMinimum
/-! # OddZeta.SingleRowCost · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Filter
open scoped Topology

/-- A nearest correction gives an upper estimate and the actual
minimizing correction gives a lower estimate, without identifying them. -/
theorem least_sandwich {k A e n : ℕ} {δ : ℝ} (hA : 0 < A) (hn : 0 < n)
    (hd : δ ≤ distZ (Witness.ray k A n e)) :
    ∃ a b : ℤ, (corrected k A e n a).den * δ / grid A n ≤ least k A e n ∧
      least k A e n ≤ (corrected k A e n b).den / grid A n := by
  let t := Witness.ray k A n e
  let b := (-1:ℤ)^n * round t
  obtain ⟨a,ha,_⟩ := least_attained hA hn k e
  have hb := least_le hA hn k e b
  refine ⟨a,b,?_,hb.trans ?_⟩
  · rw [ha,charge,div_le_iff₀ (grid_pos hA hn),mul_assoc,mul_comm _ (grid A n),
      grid_distance hA hn]
    exact mul_le_mul_of_nonneg_left (hd.trans (distZ_le _ _)) (by positivity)
  · rw [charge,le_div_iff₀ (grid_pos hA hn),mul_assoc,mul_comm _ (grid A n),grid_distance hA hn]
    unfold b
    rw [sign_twice]
    exact mul_le_of_le_one_right (by positivity) ((distZ_bounds t).2.trans (by norm_num))

/-- Pointwise transfer from simultaneous heights and a phase margin to
the logarithmic rate of the positive minimum. -/
theorem least_transfer {k A e n : ℕ} {ε : ℝ} (hA : 0 < A) (hn : 0 < n)
    (he : 3*log n/n < ε/3)
    (hg : |log (grid A n)/n - gridRate A| < ε/3)
    (hq : ∀ a : ℤ, |log (corrected k A e n a).den/n - heightRate k A| < ε/3)
    (hd : 1/(n:ℝ)^3 ≤ distZ (Witness.ray k A n e)) :
    0 < least k A e n ∧ |log (least k A e n)/n - costRate k A| < ε := by
  obtain ⟨a,b,hlo,hhi⟩ := least_sandwich hA hn hd
  have ha := Rat.den_pos (corrected k A e n a)
  have hb := Rat.den_pos (corrected k A e n b)
  have hp := grid_pos hA hn
  have hs := lt_of_lt_of_le (by positivity) hlo
  have hl := log_le_log (by positivity) hlo
  have hu := log_le_log hs hhi
  rw [log_div (by positivity) hp.ne',log_mul (by positivity) (by positivity),
    log_div one_ne_zero (by positivity), log_one,log_pow,Nat.cast_ofNat] at hl
  rw [log_div (by positivity) hp.ne'] at hu
  have hl' := div_le_div_of_nonneg_right hl (Nat.cast_nonneg n)
  have hu' := div_le_div_of_nonneg_right hu (Nat.cast_nonneg n)
  rw [sub_div,add_div,sub_div,zero_div] at hl'
  rw [sub_div] at hu'
  have he' : 0 < ε/3 := (abs_nonneg _).trans_lt hg
  have hid : costRate k A = heightRate k A - gridRate A := by
    unfold costRate heightRate gridRate
    ring
  rw [hid,abs_lt]
  refine ⟨hs,?_⟩
  constructor <;> linarith only [hl',hu',he,he',abs_lt.mp hg,abs_lt.mp (hq a),abs_lt.mp (hq b)]

/-- Both rates of the individual-row theorem hold off one bounded set.
There are no local, analytic, Diophantine or external theorem hypotheses. -/
theorem single_cost {k A : ℕ} (hk : 0 < k) (hA : 0 < A) (e : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ T : ℝ, ∀ᶠ X : ℕ in atTop, ∃ I : Finset ℕ,
      (I.card:ℝ) ≤ T ∧ ∀ n ∈ Ico X (2*X), n ∉ I →
      (∀ a : ℤ, |log (corrected k A e n a).den/n - heightRate k A| < ε) ∧
      0 < least k A e n ∧ |log (least k A e n)/n - costRate k A| < ε := by
  obtain ⟨T,hT⟩ := single_height hk hA e (by positivity : 0 < ε/3)
  obtain ⟨S,hS⟩ := ray_sparse hA hk e
  have hl : Tendsto (fun n : ℕ => log n/n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp (grid_limit hA) (ε/3) (by positivity))
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hl.eventually
    (gt_mem_nhds (by positivity : 0 < ε/9)))
  refine ⟨T+S,?_⟩
  filter_upwards [hT,hS,eventually_gt_atTop (0:ℕ),eventually_ge_atTop N,
    eventually_ge_atTop M] with X ht hs hx hX hX'
  obtain ⟨I,hi,hh⟩ := ht
  obtain ⟨J,hj,hd⟩ := hs
  refine ⟨I ∪ J,?_,?_⟩
  · refine (Nat.cast_le.mpr (card_union_le I J)).trans ?_
    rw [Nat.cast_add]
    exact add_le_add hi (Nat.cast_le.mpr hj)
  intro n hn hg
  rw [mem_union,not_or] at hg
  have hxn := (mem_Ico.mp hn).1
  have hp := hx.trans_le hxn
  have hq := hh n hn hg.1
  have h1 := hN n (hX.trans hxn)
  rw [Real.dist_eq] at h1
  have h2 : 3*log n/n < ε/3 := by
    rw [mul_div_assoc]
    linarith only [hM n (hX'.trans hxn)]
  exact ⟨fun a => (hq a).trans (by linarith),least_transfer hA hp h2 h1 hq (hd n hn hg.2)⟩

end OddZeta.SingleRow

#lint+ docBlameThm

