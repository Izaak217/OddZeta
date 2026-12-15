module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowNumerator
public import OddZeta.SingleRowCount
/-! # OddZeta.SingleRowFixedHeight · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

/-- The entropy term alone covers each endpoint logarithm when h≥1. -/
theorem fixed_lower {X h : ℝ} (hx : 1≤log X) (hh : 1≤h) (hhX : h≤X) :
    log X ≤ entropy X h ∧ 1 ≤ entropy X h := by
  have h₁ := entropy_mono zero_lt_one hh hhX
  rw [entropy,one_mul,div_one] at h₁
  exact ⟨by linarith,by linarith⟩

/-- Fixed delay keeps the number of factors at most a constant times h. -/
theorem fixed_span {X h D M : ℝ} (hh : 1≤h) (hhX : h≤X)
    (hd : 1≤D) (hm : M≤D*h) :
    M * (1 + log (X/h)) ≤ 2*D * entropy X h := by
  have hp := zero_lt_one.trans_le hh
  have h₁ := log_nonneg ((one_le_div hp).mpr hhX)
  have h₂ := hm.trans (show D*h≤2*D*h by nlinarith)
  rw [entropy,← mul_assoc (2*D)]
  exact mul_le_mul_of_nonneg_right h₂ (by linarith)

/-- A single logarithm inside the enlarged range. -/
theorem fixed_log {X h D a : ℝ} (hx : 1 ≤ log X) (hh : 1 ≤ h) (hhX : h ≤ X)
    (hd : 1 ≤ D) (ha : 0 < a) (hb : a ≤ D*X) :
    log a ≤ (1+log D) * entropy X h := by
  have hx' := (zero_lt_one.trans_le hh).trans_le hhX
  have hd' := zero_lt_one.trans_le hd
  obtain ⟨hlog,hone⟩ := fixed_lower hx hh hhX
  have ht := log_le_log ha hb
  rw [log_mul hd'.ne' hx'.ne'] at ht
  linarith only [hlog, ht, mul_le_mul_of_nonneg_left hone (log_nonneg hd)]

/-- Each actual interval clearing has entropy height with a uniform constant. -/
theorem fixed_closed {X h D : ℝ} (hx : 1 ≤ log X) (hh : 1 ≤ h) (hhX : h ≤ X)
    (hd : 1 ≤ D) {a M : ℕ} (ha : 0 < a)
    (hm : h ≤ M) (hM : (M : ℝ) ≤ D * h) (he : (a : ℝ)+M ≤ D*X) :
    log (closed a M) ≤ cost D * entropy X h := by
  have hh' := zero_lt_one.trans_le hh
  have hx' := hh'.trans_le hhX
  have hm' : 0 < (M : ℝ) := hh'.trans_le hm
  have hd' := zero_lt_one.trans_le hd
  have hj := log_nonneg ((one_le_div hh').mpr hhX)
  have hl := log_nonneg hd
  have hc := log_nonneg (show (1:ℝ) ≤ 4 by norm_num)
  have hu : log (((a : ℝ)+M) / M) ≤ log D + log (X / h) := by
    rw [← log_mul hd'.ne' (div_pos hx' hh').ne', ← mul_div_assoc]
    exact log_le_log (by positivity) ((div_le_div_of_nonneg_right he hm'.le).trans
      (div_le_div_of_nonneg_left (by positivity) hh' hm))
  have hn : 0 < M := by exact_mod_cast hm'
  have hb := binCover_pos a M
  rw [closed, Nat.cast_mul, log_mul (by positivity) (by positivity), cost, add_mul]
  refine add_le_add (fixed_log hx hh hhX hd (by positivity) (by linarith)) ?_
  refine (log_binCover a hn).trans ?_
  rw [mul_assoc (1 + log D + 2*(log 4+4))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (fixed_span hh hhX hd hM) (by positivity))
  rw [entropy]
  have hk := mul_nonneg (show 0 ≤ log D + 2*(log 4+4) by positivity) hj
  linarith only [mul_le_mul_of_nonneg_left hu hm'.le, mul_nonneg hm'.le hk]

/-- The common multiplier and the four ranges share the same logarithmic
budget. The constant D controls the range endpoints and the delay. -/
theorem fixed_clearing {A n h e : ℕ} {X D : ℝ} (hx : 1 ≤ log X) (hA : 0 < A) (hn : 0 < n)
    (hh : 1 ≤ (h : ℝ)) (hhX : (h : ℝ) ≤ X) (hd : 1 ≤ D)
    (hm : (h : ℝ) ≤ span A h e)
    (hM : (span A h e : ℝ) ≤ D * h)
    (he : ((n + A*n : ℕ) : ℝ) + span A h e ≤ D*X) :
    log (clearing A n h e) ≤ (log 2 + 40 * cost D) * entropy X h := by
  let M := span A h e
  have hb : ∀ a : ℕ, 0 < a → a ≤ n + A*n → log (closed a M) ≤ cost D * entropy X h := by
    intro a ha hle
    exact fixed_closed hx hh hhX hd ha hm hM ((add_le_add_left
      (Nat.cast_le.mpr hle) _).trans he)
  have h1 := Nat.le_mul_of_pos_left n hA
  have h2 := hb n hn (by omega)
  have h3 := hb (2*n) (by positivity) (by omega)
  have h4 := hb (A*n) (by positivity) (by omega)
  have h5 := hb (n+A*n) (by positivity) le_rfl
  have f1 := closed_pos hn M
  have f2 := closed_pos (show 0 < 2*n by positivity) M
  have f3 := closed_pos (show 0 < A*n by positivity) M
  have f4 := closed_pos (show 0 < n+A*n by positivity) M
  have hf := frame_pos hA hn M
  have htwo := mul_le_mul_of_nonneg_left (fixed_lower hx hh hhX).2
    (log_nonneg (show (1:ℝ) ≤ 2 by norm_num))
  change log (((2 * frame A n M^10 : ℕ) : ℝ)) ≤ _
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, log_mul (by positivity) (by positivity),
    log_pow, frame, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  push_cast
  linarith only [h2, h3, h4, h5, htwo]

end OddZeta.SingleRow

#lint+ docBlameThm

