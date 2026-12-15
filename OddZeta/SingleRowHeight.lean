module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowFrame

/-! # OddZeta.SingleRowHeight · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

/-- The scale on the right hand side of the short-height bound. -/
noncomputable def budget (X h : ℝ) : ℝ := entropy X h + log X ^ 2

/-- A fixed constant for each of the four endpoint-inclusive multipliers. -/
noncomputable def cost (D : ℝ) : ℝ :=
  1 + log D + (1 + log D + 2*(log 4+4)) * (2*D)

/-- On the dyadic range the budget also dominates log X and 1. -/
theorem budget_lower {X h : ℝ} (hx : 1 ≤ log X) (hh : 0 < h) (hhX : h ≤ X) :
    log X ≤ budget X h ∧ 1 ≤ budget X h := by
  have hj := log_nonneg ((one_le_div hh).mpr hhX)
  have he : 0 ≤ entropy X h := mul_nonneg hh.le (by linarith)
  have hb : log X ≤ budget X h := by unfold budget; nlinarith only [he, hx]
  exact ⟨hb, hx.trans hb⟩

/-- A single logarithm inside the enlarged range. -/
theorem bounded_log {X h D a : ℝ} (hx : 1 ≤ log X) (hh : 0 < h) (hhX : h ≤ X)
    (hd : 1 ≤ D) (ha : 0 < a) (hb : a ≤ D*X) :
    log a ≤ (1+log D) * budget X h := by
  have hx' := hh.trans_le hhX
  have hd' := zero_lt_one.trans_le hd
  obtain ⟨hlog,hone⟩ := budget_lower hx hh hhX
  have ht := log_le_log ha hb
  rw [log_mul hd'.ne' hx'.ne'] at ht
  linarith only [hlog, ht, mul_le_mul_of_nonneg_left hone (log_nonneg hd)]

/-- Absorb the extra O(log X) length allowed for the delay. -/
theorem span_entropy {X h D M : ℝ} (hx : 1 ≤ log X) (hh : 1 ≤ h) (hhX : h ≤ X)
    (hd : 1 ≤ D) (hm : M ≤ D * (h + log X)) :
    M * (1 + log (X/h)) ≤ 2*D * budget X h := by
  have hh' := zero_lt_one.trans_le hh
  have hx' := hh'.trans_le hhX
  have hj := log_nonneg ((one_le_div hh').mpr hhX)
  have hu : log (X/h) ≤ log X := log_le_log (div_pos hx' hh') (div_le_self hx'.le hh)
  refine (mul_le_mul_of_nonneg_right hm (by linarith : 0 ≤ 1 + log (X/h))).trans ?_
  rw [mul_assoc, mul_comm 2 D, mul_assoc D]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans hd)
  rw [budget, entropy]
  nlinarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ log X by linarith),
    mul_nonneg hh'.le (show 0 ≤ 1 + log (X/h) by linarith), hx]

/-- Each actual interval clearing has entropy height with a uniform constant. -/
theorem log_closed {X h D : ℝ} (hx : 1 ≤ log X) (hh : 1 ≤ h) (hhX : h ≤ X)
    (hd : 1 ≤ D) {a M : ℕ} (ha : 0 < a)
    (hm : h ≤ M) (hM : (M : ℝ) ≤ D * (h + log X)) (he : (a : ℝ)+M ≤ D*X) :
    log (closed a M) ≤ cost D * budget X h := by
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
  refine add_le_add (bounded_log hx hh' hhX hd (by positivity) (by linarith)) ?_
  refine (log_binCover a hn).trans ?_
  rw [mul_assoc (1 + log D + 2*(log 4+4))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (span_entropy hx hh hhX hd hM) (by positivity))
  rw [entropy]
  have hk := mul_nonneg (show 0 ≤ log D + 2*(log 4+4) by positivity) hj
  linarith only [mul_le_mul_of_nonneg_left hu hm'.le, mul_nonneg hm'.le hk]

/-- The common multiplier and the four ranges share the same logarithmic
budget. The constant D controls the range endpoints and the delay. -/
theorem log_clearing {A n h e : ℕ} {X D : ℝ} (hx : 1 ≤ log X) (hA : 0 < A) (hn : 0 < n)
    (hh : 1 ≤ (h : ℝ)) (hhX : (h : ℝ) ≤ X) (hd : 1 ≤ D)
    (hm : (h : ℝ) ≤ span A h e)
    (hM : (span A h e : ℝ) ≤ D * (h + log X))
    (he : ((n + A*n : ℕ) : ℝ) + span A h e ≤ D*X) :
    log (clearing A n h e) ≤ (log 2 + 40 * cost D) * budget X h := by
  let M := span A h e
  have hb : ∀ a : ℕ, 0 < a → a ≤ n + A*n → log (closed a M) ≤ cost D * budget X h := by
    intro a ha hle
    exact log_closed hx hh hhX hd ha hm hM ((add_le_add_left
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
  have htwo := mul_le_mul_of_nonneg_left (budget_lower hx (zero_lt_one.trans_le hh) hhX).2
    (log_nonneg (show (1:ℝ) ≤ 2 by norm_num))
  change log (((2 * frame A n M^10 : ℕ) : ℝ)) ≤ _
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, log_mul (by positivity) (by positivity),
    log_pow, frame, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  push_cast
  linarith only [h2, h3, h4, h5, htwo]

/-- One explicit fixed envelope for a grid B = A+1 and delay e ≤ C log X. -/
noncomputable def envelope (A : ℕ) (C : ℝ) : ℝ := 3*((A:ℝ)+1)+C

/-- All dyadic endpoint constraints needed in the entropy estimate. -/
theorem dyadic_span {A n h e : ℕ} {X C : ℝ}
    (hX : 1 ≤ log X) (hC : 0 ≤ C) (hn : (n : ℝ) ≤ 2*X)
    (hh : 1 ≤ (h : ℝ)) (hhX : (h : ℝ) ≤ X) (he : (e : ℝ) ≤ C * log X) :
    let D := envelope A C
    1 ≤ D ∧ (h : ℝ) ≤ span A h e ∧
    (span A h e : ℝ) ≤ D * (h + log X) ∧ ((n+A*n : ℕ) : ℝ) + span A h e ≤ D * X := by
  have hx : 0 ≤ X := by linarith
  have hlog : 0 ≤ log X := by linarith
  have ha : 0 ≤ (A:ℝ) := by positivity
  have he' := he.trans (mul_le_mul_of_nonneg_left (log_le_self hx) hC)
  dsimp only [envelope, span]
  push_cast
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · nlinarith only [mul_nonneg ha (show (0:ℝ) ≤ h by positivity), show (0:ℝ) ≤ e by positivity]
  · have h1 := mul_nonneg (add_nonneg ha zero_le_one) (show 0 ≤ (h : ℝ) by positivity)
    have h2 := mul_nonneg (add_nonneg ha zero_le_one) hlog
    have h3 := mul_nonneg hC (show 0 ≤ (h : ℝ) by positivity)
    linarith only [he,h1,h2,h3]
  · linarith only [he', mul_le_mul_of_nonneg_left hn (add_nonneg ha zero_le_one),
      mul_le_mul_of_nonneg_left hhX (add_nonneg ha zero_le_one)]

/-- Explicit entropy estimate for the clearing of the actual dyadic rows. -/
theorem dyadic_clearing {A n h e : ℕ} {X C : ℝ} (hA : 0 < A) (hn : 0 < n)
    (hX : 1 ≤ log X) (hC : 0 ≤ C) (hnX : (n : ℝ) ≤ 2*X)
    (hh : 1 ≤ (h : ℝ)) (hhX : (h : ℝ) ≤ X) (he : (e : ℝ) ≤ C * log X) :
    log (clearing A n h e) ≤ (log 2 + 40 * cost (envelope A C)) * budget X h := by
  obtain ⟨hd,hm,hM,hend⟩ := dyadic_span (A:=A) hX hC hnX hh hhX he
  exact log_clearing hX hA hn hh hhX hd hm hM hend

end OddZeta.SingleRow

#lint+ docBlameThm

