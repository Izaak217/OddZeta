module

import Batteries.Tactic.Lint
public import Mathlib.Analysis.Real.Pi.Leibniz
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # OddZeta.V3.QuotientAlternating · v3.0.0

Ordinary limits for the two circular residue classes. In order one we use
convergent partial sums. An unordered infinite sum would discard the intended
conditionally convergent quantities.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient

open Finset Filter Topology

/-- First m alternating terms at the positive affine denominator a·v+b. -/
def alternatingPartial (a b k m : ℕ) : ℝ :=
  ∑ v ∈ range m, (-1 : ℝ) ^ v / ((a : ℝ) * v + b) ^ k

/-- Ordinary limit of the alternating partial sums. -/
def alternatingValue (a b k : ℕ) : ℝ := limUnder atTop (alternatingPartial a b k)

/-- Convergence in every positive order, including order one. -/
theorem alternating_tendsto {a b k : ℕ} (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) :
    Tendsto (alternatingPartial a b k) atTop (𝓝 (alternatingValue a b k)) := by
  let f := fun n : ℕ => (((a : ℝ) * n + b)⁻¹) ^ k
  have hf : Antitone f := by
    intro m n hmn
    unfold f
    gcongr
  have ht : Tendsto (fun n : ℕ => (a : ℝ) * n + b) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by exact_mod_cast ha))
  have h0 : Tendsto f atTop (𝓝 0) := by
    simpa only [f, Pi.inv_apply, zero_pow hk.ne'] using ht.inv_tendsto_atTop.pow k
  obtain ⟨u, hu⟩ := hf.tendsto_alternating_series_of_tendsto_zero h0
  have he : Tendsto (alternatingPartial a b k) atTop (𝓝 u) := by
    unfold alternatingPartial
    simpa only [f, div_eq_mul_inv, inv_pow] using hu
  rw [alternatingValue, he.limUnder_eq]
  exact he

/-- Beta in the real conductor-four normalization. -/
def beta (k : ℕ) : ℝ := alternatingValue 2 1 k

/-- Eta in the alternating harmonic normalization. -/
def eta (k : ℕ) : ℝ := alternatingValue 1 1 k

/-- The first beta coordinate recovers π/4 by the Leibniz series. -/
theorem beta_one : beta 1 = Real.pi / 4 := by
  refine tendsto_nhds_unique (alternating_tendsto (a := 2) (b := 1) (k := 1)
    (by decide) (by decide) (by decide)) ?_
  unfold alternatingPartial
  simpa only [Nat.cast_ofNat, Nat.cast_one, pow_one] using Real.tendsto_sum_pi_div_four

/-- Unshifted positive-index sums with exactly m terms. -/
def ordinaryPartial (k m : ℕ) : ℝ := ∑ n ∈ range m, 1 / ((n : ℝ) + 1) ^ k

/-- Exact even truncation formula. It compares finite quantities on both sides. -/
theorem eta_even (k n : ℕ) :
    alternatingPartial 1 1 k (n * 2) =
      ordinaryPartial k (n * 2) - 2 / (2 : ℝ) ^ k * ordinaryPartial k n := by
  induction n with
  | zero => simp [alternatingPartial, ordinaryPartial]
  | succ n ih =>
    have hm : (n + 1) * 2 = n * 2 + 1 + 1 := by omega
    have hpow : (-1 : ℝ) ^ (n * 2) = 1 := by rw [Nat.mul_comm, pow_mul, neg_one_sq, one_pow]
    have he : ((↑(n * 2 + 1) : ℝ) + 1) = 2 * ((n : ℝ) + 1) := by
      push_cast
      ring
    rw [hm]
    unfold alternatingPartial ordinaryPartial at *
    rw [sum_range_succ, sum_range_succ, ih, sum_range_succ _ (n * 2 + 1),
      sum_range_succ _ (n * 2), sum_range_succ _ n, pow_succ (-1 : ℝ) (n * 2), hpow]
    simp only [Nat.cast_one, one_mul, he, mul_pow]
    ring

/-- Ordinary harmonic numbers in the indexing used for the even truncations. -/
theorem ordinary_one (n : ℕ) : ordinaryPartial 1 n = (_root_.harmonic n : ℝ) := by
  simp [ordinaryPartial, _root_.harmonic]

/-- The subsequence indexed by even term counts is cofinal. -/
theorem twice_tendsto : Tendsto (fun n : ℕ => n * 2) atTop atTop :=
  tendsto_atTop_mono (fun n => by change n ≤ n * 2; omega) tendsto_id

/-- The eta value of order one is log 2, obtained after taking the even subsequence. -/
theorem eta_one : eta 1 = Real.log 2 := by
  have h := Real.tendsto_harmonic_sub_log
  have hs := ((h.comp twice_tendsto).sub h).add_const (Real.log 2)
  rw [sub_self, zero_add] at hs
  apply tendsto_nhds_unique ((alternating_tendsto (a := 1) (b := 1) (k := 1)
    (by decide) (by decide) (by decide)).comp twice_tendsto)
  apply hs.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [Function.comp_apply, eta_even, ordinary_one, pow_one, Nat.cast_mul, Nat.cast_ofNat]
  rw [Real.log_mul (by positivity) (by norm_num)]
  ring

/-- The second circle coordinate in each order is exactly eta divided by 2^k. -/
theorem circle_eta {k : ℕ} (hk : 0 < k) :
    alternatingValue 2 2 k = eta k / (2 : ℝ) ^ k := by
  apply tendsto_nhds_unique (alternating_tendsto (by decide : 0 < 2) (by decide : 0 < 2) hk)
  apply ((alternating_tendsto (by decide : 0 < 1) (by decide : 0 < 1) hk).div_const
    ((2 : ℝ) ^ k)).congr'
  filter_upwards with m
  rw [alternatingPartial, alternatingPartial, sum_div]
  apply sum_congr rfl
  intro v _
  rw [Nat.cast_one, one_mul, Nat.cast_ofNat, show (2 : ℝ) * v + 2 = 2 * (v + 1) by ring,
    mul_pow]
  field_simp

end OddZeta.V3.Quotient

#lint+ docBlameThm
