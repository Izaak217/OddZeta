module

import Batteries.Tactic.Lint
public import OddZeta.RaysAsymptotic
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysTail · v0.3.1

Elimination of the active-window hypothesis by positivity and monotonicity.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Ray

open Filter Finset Curve Topology


open Real FreeStarts

variable {A k : ℕ}

/-- The first integer delay whose multiplier is at least the square of
the index. -/
def cutoff (A n : ℕ) : ℕ := ⌈2*log n / point A⌉₊

/-- The cutoff exceeds the target multiplier. -/
theorem cutoff_lower (hA : 0 < A) {n : ℕ} (hn : 0 < n) :
    (n:ℝ)^2 ≤ multiplier A (cutoff A n) := by
  apply (log_le_log_iff (by positivity) (exp_pos _)).mp
  rw [log_exp,log_pow,Nat.cast_ofNat]
  exact (div_le_iff₀ (point_pos hA)).mp (Nat.le_ceil _)

/-- The same cutoff lies in a fixed logarithmic window. -/
theorem cutoff_log (hA : 0 < A) :
    ∀ᶠ n : ℕ in atTop, (cutoff A n:ℝ) ≤ 3 / point A * log n := by
  have hl := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (point A))
  filter_upwards [hl] with n hn
  change point A ≤ log n at hn
  have hp := point_pos hA
  have h : 0 ≤ 2*log n / point A := by have := hp.le.trans hn; positivity
  apply (Nat.ceil_lt_add_one h).le.trans
  field_simp
  linarith

/-- A family satisfying the logarithmic bound has a genuine uniform slope
limit along the chosen delays. -/
theorem scaled_limit (hA : 0 < A) (hk : 0 < k) {e : ℕ → ℕ} {L : ℝ}
    (he : ∀ᶠ n : ℕ in atTop, (e n:ℝ) ≤ L * log n) :
    Tendsto (fun n : ℕ => multiplier A (e n) * Witness.ray k A n (e n) / n) atTop
      (𝓝 (slope A k)) := by
  let J := data hA hk
  have hu : (atTop : Filter ℕ) ≤ atTop := le_rfl
  have hs := slow_of_log hu he
  obtain ⟨B,hB⟩ := budget hA L
  obtain ⟨K,b,hb⟩ := (remainder hA hk B).bound
  have hr : Saving atTop (fun n => J.remainder n (e n)
      (multiplier A (e n) * Witness.ray k A n (e n))) := by
    apply (((Slow.const hu K).mul (((Slow.const hu 1).add hs hu).pow hu b) hu).over_index hu).mono
    filter_upwards [he,hb,eventually_gt_atTop (0:ℕ)] with n hn hh hp
    apply le_trans _ (le_abs_self _)
    simpa only [eps,pow_one,one_mul,div_eq_mul_inv] using hh _ (hB n hp _ hn)
  have h := (((hr.slow hu).add (J.corr_slow hu hs) hu).over_index hu).slow hu
  have ht := ((h.add (J.offset_slow hu hs) hu).over_index hu).limit hu
  have H := ht.add_const J.a
  rw [zero_add] at H
  refine H.congr' ?_
  filter_upwards [index_ge hu] with n hn
  have hp : (n:ℝ) ≠ 0 := by linarith
  unfold Jet.remainder
  field_simp
  ring

/-- At the selected logarithmic cutoff the original, unscaled phase is
already smaller than one half. -/
theorem cutoff_small (hA : 0 < A) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, Witness.ray k A n (cutoff A n) < 1/2 := by
  have h := (scaled_limit hA hk (cutoff_log hA)).eventually
    (gt_mem_nhds (lt_add_one (slope A k)))
  have hl := tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (2*(slope A k+1)))
  filter_upwards [h,hl,eventually_gt_atTop (0:ℕ)] with n ht hl hn
  change multiplier A (cutoff A n) * Witness.ray k A n (cutoff A n) / n < slope A k+1 at ht
  change 2*(slope A k+1) < (n:ℝ) at hl
  have hu := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cutoff_lower hA hn)
      (ray_pos hA hn k (cutoff A n)).le) (Nat.cast_nonneg (α:=ℝ) n)
  rw [show (n:ℝ)^2 * Witness.ray k A n (cutoff A n)/n =
    n * Witness.ray k A n (cutoff A n) by field_simp] at hu
  have hv := hu.trans_lt ht
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℝ) n)
  linarith

/-- The exact ray is monotone, so every active start is inside the same
logarithmic window. -/
theorem active (hA : 0 < A) (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ e : ℕ, 1/2 ≤ |Witness.ray k A n e| →
      (e:ℝ) ≤ 3 / point A * log n := by
  filter_upwards [cutoff_small hA hk,cutoff_log hA,eventually_gt_atTop (0:ℕ)]
    with n hs hc hn
  intro e he
  rw [abs_of_pos (ray_pos hA hn k e)] at he
  have hd : e < cutoff A n := lt_of_not_ge fun h =>
    hs.not_ge (he.trans (ray_antitone hA hn k h))
  exact (Nat.cast_le.mpr hd.le).trans hc

/-- Actual polynomial-ray data for the arbitrary-delay theorem. All fields
follow from the integral, its moments, and the fixed logarithmic center. -/
def actual (hA : 0 < A) (hk : 0 < k) : FreeStarts.Ray (Witness.ray k A) where
  jet := data hA hk
  p := (A+1)^4
  q := A^4
  hq := by positivity
  hp := Nat.pow_le_pow_left (Nat.le_succ _) _
  delay := id
  window := ⟨3 / point A,active hA hk⟩
  expansion := by
    obtain ⟨B,hB⟩ := budget hA (3 / point A)
    obtain ⟨K,b,h⟩ := (remainder hA hk B).bound
    refine ⟨K,b,?_⟩
    filter_upwards [active hA hk,h,eventually_gt_atTop (0:ℕ)] with n ha hn hp
    intro e he
    simpa only [id_eq,multiplier_eq hA,eps,pow_one,one_mul,div_eq_mul_inv]
      using hn e (hB n hp e (ha e he))

end OddZeta.Asym.Ray
end

#lint+ docBlameThm
