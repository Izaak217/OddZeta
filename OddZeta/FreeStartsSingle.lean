module

import Batteries.Tactic.Lint
public import OddZeta.FreeStartsEscape
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.FreeStartsSingle · v0.3.1

A uniform one-coordinate bound from the two systems of Section 6.
-/

@[expose] public section

noncomputable section
namespace OddZeta.FreeStarts

open Filter Finset Curve Topology


/-- The finite factor shared by a row and its rescaled correction. -/
def jointWeight (S : Finset Nat.Primes) (n : ℕ) (m : ℚ) : ℝ :=
  localWeight S n * localWeight S m

/-- The joint finite factor is nonnegative. -/
theorem joint_nonneg (S : Finset Nat.Primes) (n : ℕ) (m : ℚ) :
    0 ≤ jointWeight S n m := mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _)

/-- Natural-number local weights are at most one. -/
theorem weight_nat_le (S : Finset Nat.Primes) (n : ℕ) : localWeight S n ≤ 1 := by
  simpa using weight_int_le S n

namespace Jet

variable (J : Jet) {v : Ultrafilter ℕ} {m : ℕ → ℚ} {e : ℕ → ℕ} {S : Finset Nat.Primes}

/-- The weighted value of the corrected mixed form cannot have a fixed
power saving. Both the bounded and the divergent delay are covered. -/
theorem mixed_no_saving (C : CoordinateSubspace) (hu : (v:Filter ℕ) ≤ atTop)
    (hm : Admissible v S m)
    (hw : ∀ᶠ n in (v:Filter ℕ), jointWeight S n (m n) ≤ 1)
    (hl : Tendsto (fun n : ℕ => (m n:ℝ)/n) (v:Filter ℕ) (𝓝 J.a))
    (he : Slow v (fun n => (e n:ℝ))) :
    ¬ Saving v (fun n => ((n:ℝ) * J.dev n (e n) (m n) - J.corr (e n)) *
      jointWeight S n (m n)) := by
  intro hs
  have hw' : Slow v (fun n => jointWeight S n (m n)) := by
    apply (Slow.const hu 1).mono
    filter_upwards [hw] with n hn
    simpa only [abs_of_nonneg (joint_nonneg S n (m n)), abs_one] using hn
  have hL : Slow v (fun n => (n:ℝ) * J.dev n (e n) (m n) * jointWeight S n (m n)) := by
    apply ((hs.slow hu).add ((J.corr_slow hu he).mul hw' hu) hu).mono
    exact .of_forall (fun n => by rw [sub_mul, sub_add_cancel])
  rcases delay_dichotomy v e with ⟨k,hk⟩ | htop
  · have h := fixed_free hu J.ht hl
    apply h.noSaving hu C (by decide) (fixed_admissible hu hm)
      (Approx.quadMatrix J.a (J.offset k) (J.corr k)) (Approx.quad_independent _ _ _)
      (Approx.quad_mem J.ha (J.offset_mem k) (J.corr_mem k))
    apply (hs.mul (hL.pow hu 3) hu).mono
    filter_upwards [hk] with n hn
    rw [hn, J.fixed_arch, fixed_finite, ← jointWeight]
    simp only [abs_mul, abs_pow, abs_abs, abs_of_nonneg (joint_nonneg S n (m n))]
    exact le_of_eq (by ring)
  · have h := weighted_free hu J.ht hl he htop
    apply h.noSaving hu C (by decide) (admissible hu hm he) J.forms J.independent J.mem
    have het : Slow v (fun n => localWeight S (e n)) := by
      apply (Slow.const hu 1).mono
      exact .of_forall fun n => by
        rw [abs_of_nonneg (weight_nonneg _ _), abs_one]
        exact weight_nat_le _ _
    apply (hs.mul ((hL.pow hu 5).mul ((he.mul het hu).pow hu 16) hu) hu).mono
    filter_upwards with n
    rw [J.arch, finite, ← jointWeight]
    simp only [abs_mul, abs_pow, abs_abs, abs_of_nonneg (joint_nonneg S n (m n)),
      abs_of_nonneg (weight_nonneg S (e n)), abs_of_nonneg (Nat.cast_nonneg (e n) : (0:ℝ) ≤ e n)]
    exact le_of_eq (by ring)

/-- The scaled remainder after retaining the first two corrections. -/
def remainder (n e : ℕ) (z : ℝ) : ℝ :=
  (n:ℝ) * (z - (J.a*n + J.offset e)) - J.corr e

/-- The corrected polynomial or ordinary phase inherits the lower bound
whenever the scaled remainder saves some fixed power. -/
theorem phase_no_saving (C : CoordinateSubspace) (hu : (v:Filter ℕ) ≤ atTop)
    (hm : Admissible v S m)
    (hw : ∀ᶠ n in (v:Filter ℕ), jointWeight S n (m n) ≤ 1)
    (hl : Tendsto (fun n : ℕ => (m n:ℝ)/n) (v:Filter ℕ) (𝓝 J.a))
    (he : Slow v (fun n => (e n:ℝ))) {z : ℕ → ℝ}
    (hr : Saving v (fun n => J.remainder n (e n) (z n))) :
    ¬ Saving v (fun n => (n:ℝ) * ((m n:ℝ) - z n) * jointWeight S n (m n)) := by
  intro h
  have hw' : Slow v (fun n => jointWeight S n (m n)) := by
    apply (Slow.const hu 1).mono
    filter_upwards [hw] with n hn
    simpa only [abs_of_nonneg (joint_nonneg S n (m n)), abs_one] using hn
  apply J.mixed_no_saving C hu hm hw hl he
  apply (h.add (hr.mul hw' hu) hu).mono
  filter_upwards with n
  apply le_of_eq
  congr 1
  unfold remainder dev
  ring

/-- The affine form can be charged to the true error with only
subpolynomial loss, on the same rows and with the same correction. -/
theorem charge (C : CoordinateSubspace) (hu : (v:Filter ℕ) ≤ atTop)
    (hm : Admissible v S m)
    (hw : ∀ᶠ n in (v:Filter ℕ), jointWeight S n (m n) ≤ 1)
    (hl : Tendsto (fun n : ℕ => (m n:ℝ)/n) (v:Filter ℕ) (𝓝 J.a))
    (he : Slow v (fun n => (e n:ℝ))) {z : ℕ → ℝ}
    (hr : Saving v (fun n => J.remainder n (e n) (z n))) :
    ∃ p : ℕ → ℝ, Slow v p ∧
      ∀ᶠ n in (v:Filter ℕ), |J.dev n (e n) (m n)| ≤ |p n| * |(m n:ℝ) - z n| := by
  let f : ℕ → ℝ := fun n => (n:ℝ) * ((m n:ℝ) - z n)
  have hn : ¬ Saving v f := by
    intro h
    apply J.phase_no_saving C hu hm hw hl he hr
    apply h.mono
    filter_upwards [hw] with n hn
    rw [abs_mul, abs_of_nonneg (joint_nonneg S n (m n))]
    exact mul_le_of_le_one_right (abs_nonneg _) hn
  have hi : Slow v (fun n => (f n)⁻¹) := by
    intro δ hd
    filter_upwards [lower_of_no_saving hn hd, index_ge hu] with n ha hb
    rw [abs_inv]
    have hp : 0 < (n:ℝ) := by linarith
    rw [Real.rpow_neg hp.le] at ha
    simpa using one_div_le_one_div_of_le (by positivity : 0 < ((n:ℝ)^δ)⁻¹) ha.le
  let p := fun n => 1 + (J.remainder n (e n) (z n) + J.corr (e n)) * (f n)⁻¹
  refine ⟨p, (Slow.const hu 1).add (((hr.slow hu).add (J.corr_slow hu he) hu).mul hi hu) hu, ?_⟩
  filter_upwards [lower_of_no_saving hn one_pos, index_ge hu] with n ha hb
  have hp : 0 < (n:ℝ) := by linarith
  have hf : f n ≠ 0 := abs_pos.mp ((Real.rpow_pos_of_pos hp _).trans ha)
  have hx : J.dev n (e n) (m n) = p n * ((m n:ℝ) - z n) := by
    have hmul : (n:ℝ) * J.dev n (e n) (m n) = p n * f n := by
      unfold p
      rw [add_mul, mul_assoc _ (f n)⁻¹, inv_mul_cancel₀ hf]
      unfold f dev remainder
      ring
    apply mul_left_cancel₀ hp.ne'
    rw [hmul]
    unfold f
    ring
  rw [hx, abs_mul]

end Jet

end OddZeta.FreeStarts
end

#lint+ docBlameThm
