module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixTransfer · v3.0.0

Comparison and minimization for rational trials without a uniform
rounding assumption on rejected rows.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

variable {ι : Type} {u : ℕ → ι → ℝ} {v : ℕ → ι → ℚ}

/-- A strict half-unit bound implies equality with the nearest integer. -/
theorem nearest {x : ℝ} {a : ℤ} (h : |x-a| < 1/2) : round x = a := by
  rw [round_eq_iff,Set.mem_Ico]
  obtain ⟨hl,hr⟩ := abs_lt.mp h
  constructor <;> linarith only [hl,hr]

/-- The strict loss margin shrinks every permitted width simultaneously,
including in dimension one. -/
theorem small_width {d : ℕ} (hd : d ≠ 0) {δ κ : ℝ} (hk : κ < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ M : ℝ, 1 ≤ M → M ≤ (X:ℝ)^(1-δ) →
      width d M X κ < 1/4 := by
  have hpow : 0 < (δ-κ)*(1/(d:ℝ)) := mul_pos (sub_pos.mpr hk) (by positivity)
  have ht := (tendsto_rpow_neg_atTop hpow).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually
    (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with X hx h
  have hx' : 0 < (X:ℝ) := by positivity
  intro M hM hm
  have h₀ : 0 < M := zero_lt_one.trans_le hM
  have ha : M/X * (X:ℝ)^κ ≤ (X:ℝ)^(-(δ-κ)) := by
    apply (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hm hx'.le) (Real.rpow_nonneg hx'.le κ)).trans
    rw [← Real.rpow_sub_one hx'.ne',← Real.rpow_add hx']
    exact le_of_eq (congrArg (fun e : ℝ => (X:ℝ)^e) (by ring))
  unfold width
  apply lt_of_le_of_lt (Real.rpow_le_rpow (by positivity) ha (by positivity)) _
  rw [← Real.rpow_mul hx'.le,neg_mul]
  exact h

/-- A rational comparison of order two has error at most one fourth of
one reciprocal block unit on the entire finite search interval. -/
theorem uniform_error [Fintype ι] (he : ∀ i, Err 2 (fun n => u n i - (v n i:ℝ))) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ Ico X (2*X), ∀ i,
      |u n i - (v n i:ℝ)| ≤ 1/(X:ℝ)/4 := by
  have hb := eventually_all.mpr (fun i => Witness.reciprocal_error
    (a := fun n => u n i) (b := fun n => v n i) (he i))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with X hx hp
  intro n hn i
  have hl := (mem_Ico.mp hn).1
  exact (hN n (hx.trans hl) i).trans (div_le_div_of_nonneg_right
    (one_div_le_one_div_of_le (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hl)) (by norm_num))

variable {w : ℝ} {i : ι} {n : ℕ}

/-- A genuine witness is still the same nearest integer in the rational
search, with residual at most three quarters of the width. -/
theorem comparator {x : ℝ} (hw : w < 1/4)
    (he : |x - (v n i:ℝ)| ≤ w/4) (hd : distZ x < w/2) :
    round x = corrections v n i ∧ (Witness.residual v n i:ℝ) ≤ 3*w/4 := by
  have hu : |(v n i:ℝ) - round x| < 3*w/4 := by
    rw [abs_sub_comm] at he
    unfold distZ at hd
    exact lt_of_le_of_lt (abs_sub_le _ x _) (by linarith only [he,hd])
  have hr : round x = corrections v n i := by
    rw [corrections,← Rat.round_cast (α := ℝ)]
    exact (nearest (by linarith only [hu,hw] : |(v n i:ℝ) - round x| < 1/2)).symm
  refine ⟨hr,?_⟩
  rw [Witness.residual,← hr]
  push_cast
  exact hu.le

/-- The minimizer of the rational comparison is a nearest correction on
the true phase. Other rows may have ambiguous rounding. -/
theorem minimizer {x : ℝ} (hw : w < 1/4)
    (he : |x - (v n i:ℝ)| ≤ w/4) (hd : (Witness.residual v n i:ℝ) ≤ 3*w/4) :
    round x = corrections v n i ∧ distZ x ≤ w := by
  have hu : |x - (corrections v n i:ℝ)| ≤ w := by
    rw [Witness.residual] at hd
    push_cast at hd
    exact (abs_sub_le _ (v n i:ℝ) _).trans (by linarith only [he,hd])
  have hr := nearest (hu.trans_lt (by linarith only [hw]))
  exact ⟨hr,by rw [distZ,hr]; exact hu⟩

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
