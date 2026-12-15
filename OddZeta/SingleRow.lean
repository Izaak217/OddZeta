module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowLocal

/-! # OddZeta.SingleRow · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

/-- A concrete large-X condition for a fixed power of log X. -/
theorem log_power {X T : ℝ} (hX : 1 ≤ X) (m : ℕ)
    (h : T * (m+1).factorial ≤ log X) : T * log X ^ m ≤ X := by
  have h0 := log_nonneg hX
  have hb := Real.pow_div_factorial_le_exp (log X) h0 (m+1)
  rw [exp_log (by linarith), div_le_iff₀ (by positivity), pow_succ] at hb
  apply le_of_mul_le_mul_right _ (show 0 < ((m+1).factorial : ℝ) by positivity)
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right h (pow_nonneg h0 m)).trans (by rwa [mul_comm])

/-- The block remainder is harmless uniformly over the range R³ ≤ X,
equivalently a deviation of at least X to the power two thirds. -/
theorem remainder {X T R : ℝ} (hX : 1 ≤ X) (hR : 0 < R) (hRX : R^3 ≤ X)
    (h : T^3 * (7 : ℕ).factorial ≤ log X) :
    T * R^2 * log X^2 ≤ X := by
  have hlog := log_power hX 6 h
  have hX0 : 0 ≤ X := by linarith
  have h1 : (T * R^2 * log X^2)^3 ≤ X^3 := by
    calc
      _ = T^3 * log X^6 * (R^3)^2 := by ring
      _ ≤ X * X^2 := mul_le_mul hlog (pow_le_pow_left₀ (by positivity) hRX _) (sq_nonneg _) hX0
      _ = _ := by ring
  by_contra! hgt
  exact (not_lt_of_ge h1) (pow_lt_pow_left₀ hgt hX0 (by decide))

/-- Each exceptional row may have its own correction. Its missing-prime set
must be the same one used in the pairwise comparison. -/
theorem ray_tail {X : ℕ} {I : Finset ℕ} (hI : I ⊆ Ico X (2*X))
    (P : Finset ℕ) (M : ℕ → Finset ℕ) {A C D Δ : ℝ}
    (hX : 1 ≤ (X : ℝ)) (hA : 0 < A) (hC : 0 < C) (hD : 0 < D)
    (hΔ : 0 < Δ) (hΔX : Δ ≤ X) (hrange : ((X : ℝ) / Δ)^3 ≤ X)
    (hlarge : (4 * A * C * D^2)^3 * (7 : ℕ).factorial ≤ log X)
    (hU : mass P ≤ A * X) (hM : ∀ n ∈ I, M n ⊆ P)
    (hbad : ∀ n ∈ I, ∃ q W : ℕ, 0 < q ∧ 0 < W ∧ LocalOrders q W (M n) D Δ ∧
      Δ ≤ |log q - log W|)
    (hp : ∀ n ∈ I, ∀ m ∈ I, n < m →
      mass (M n ∩ M m) ≤ C * (entropy X ((m : ℝ) - n) + log X^2)) :
    (I.card : ℝ) ≤ (4 * A * D * shrink A C D) * (X / Δ)^3 * (1 + log (X / Δ)) := by
  have hx := zero_lt_one.trans_le hX
  have hr := div_pos hx hΔ
  refine count_tail hI P M hx hA hC hD ((one_le_div hΔ).mpr hΔX)
    (remainder hX hr hrange hlarge) hU hM ?_ hp
  intro n hn
  obtain ⟨q,W,hq,hW,ho,hb⟩ := hbad n hn
  exact (show (X : ℝ) / (D * (X / Δ)) = Δ / D by field_simp).le.trans (ho.loss hq hW hD hb)

/-- A denominator outside the closed binary band has lost more than
b log 2 in one of the two directions. -/
theorem outside_band {q W b : ℕ} (hq : 0 < q) (hW : 0 < W)
    (h : ¬ (W ≤ 2^b * q ∧ q ≤ 2^b * W)) :
    b * log 2 ≤ |log q - log W| := by
  by_cases h1 : W ≤ 2^b * q
  · have ht : (2 : ℝ)^b * W < q := by exact_mod_cast lt_of_not_ge (fun h2 => h ⟨h1, h2⟩)
    have hb := log_lt_log (by positivity) ht
    rw [log_mul (by positivity) (by positivity), log_pow] at hb
    exact (by linarith : b * log 2 ≤ log q - log W).trans (le_abs_self _)
  · have ht : (2 : ℝ)^b * q < W := by exact_mod_cast lt_of_not_ge h1
    have hb := log_lt_log (by positivity) ht
    rw [log_mul (by positivity) (by positivity), log_pow] at hb
    exact (by linarith : b * log 2 ≤ -(log q - log W)).trans (neg_le_abs _)

/-- The binary width b = floor(X / ceil(log₂ X)) has reciprocal scale at
most 16 log X, including both integer roundings. -/
theorem binary_width {X : ℕ} (hX : 1 < X) :
    let Δ : ℝ := (X / Nat.clog 2 X : ℕ) * log 2
    0 < Δ ∧ Δ ≤ X ∧ X / Δ ≤ 16 * log X := by
  let L := Nat.clog 2 X
  let b := X / L
  have hL : 0 < L := Nat.clog_pos (by decide) hX
  have hLX : L ≤ X := Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide)).le
  have hb : 1 ≤ b := Nat.div_pos hLX hL
  have hb' : 1 ≤ (b : ℝ) := by exact_mod_cast hb
  have h2 : 1/2 ≤ log 2 := by
    have he := log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
    rw [log_inv] at he
    linarith
  have h2' : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hx2 : log 2 ≤ log X := log_le_log (by norm_num) (by exact_mod_cast hX)
  have hL' : (L : ℝ) ≤ 4 * log X := by
    have he : (2 : ℝ)^L.pred < X := by exact_mod_cast Nat.pow_pred_clog_lt_self 2 hX
    have he' := log_lt_log (by positivity) he
    rw [log_pow, Nat.pred_eq_sub_one, Nat.cast_sub hL, Nat.cast_one] at he'
    have hl : 1 ≤ (L : ℝ) := by exact_mod_cast hL
    nlinarith only [h2,hx2,he',mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hl)]
  have hk : (X : ℝ) < L * ((b : ℝ) + 1) := by exact_mod_cast Nat.lt_mul_div_succ X hL
  have hp : 0 < (b : ℝ) * log 2 := mul_pos (by linarith) (by linarith)
  refine ⟨hp, ?_, (div_le_iff₀ hp).mpr ?_⟩
  · have hle : (b : ℝ) ≤ X := by exact_mod_cast Nat.div_le_self X L
    exact (mul_le_of_le_one_right (by positivity) h2').trans hle
  · calc
      _ ≤ _ := hk.le
      _ ≤ (4 * log X) * (2 * (b : ℝ)) :=
        mul_le_mul hL' (by linarith) (by positivity) (by linarith)
      _ ≤ 16 * log X * ((b : ℝ) * log 2) := by
        nlinarith only [mul_le_mul_of_nonneg_left h2
          (show 0 ≤ 16 * log X * b by have := log_natCast_nonneg X; positivity)]

/-- The binary exception estimate used in the common selection in Section 9.
The functions q and W may be specialized to any one polynomial coordinate.
Only local orders, the ambient prime budget and a pair estimate enter. -/
theorem binary_tail {X : ℕ} (P : Finset ℕ) (M : ℕ → Finset ℕ) (q W : ℕ → ℕ)
    {A C D : ℝ} (hX : 1 < X) (hA : 0 < A) (hC : 0 < C) (hD : 0 < D)
    (hsize : (16 : ℝ)^3 * (4 : ℕ).factorial ≤ log X)
    (hlarge : (4 * A * C * D^2)^3 * (7 : ℕ).factorial ≤ log X)
    (hU : mass P ≤ A * X) (hM : ∀ n ∈ Ico X (2*X), M n ⊆ P)
    (ho : ∀ n ∈ Ico X (2*X), 0 < q n ∧ 0 < W n ∧
      LocalOrders (q n) (W n) (M n) D ((X / Nat.clog 2 X : ℕ) * log 2))
    (hp : ∀ n ∈ Ico X (2*X), ∀ m ∈ Ico X (2*X), n < m →
      mass (M n ∩ M m) ≤ C * (entropy X ((m : ℝ) - n) + log X^2)) :
    let b := X / Nat.clog 2 X
    (((Ico X (2*X)).filter (fun n => ¬ (W n ≤ 2^b * q n ∧ q n ≤ 2^b * W n))).card : ℝ)
      ≤ (4 * A * D * shrink A C D * 16^4) * (log X)^4 := by
  let b := X / Nat.clog 2 X
  let Δ := (b : ℝ) * log 2
  let I := (Ico X (2*X)).filter (fun n => ¬ (W n ≤ 2^b * q n ∧ q n ≤ 2^b * W n))
  have hi : I ⊆ Ico X (2*X) := filter_subset _ _
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hX.le
  obtain ⟨hΔ,hΔX,hR⟩ := binary_width hX
  have hr := div_pos (zero_lt_one.trans_le hx) hΔ
  have hrange : ((X : ℝ) / Δ)^3 ≤ X := by
    refine (pow_le_pow_left₀ hr.le hR 3).trans ?_
    rw [mul_pow]
    exact log_power hx 3 hsize
  have hbad : ∀ n ∈ I, ∃ q' W' : ℕ, 0 < q' ∧ 0 < W' ∧ LocalOrders q' W' (M n) D Δ ∧
      Δ ≤ |log q' - log W'| := by
    intro n hn
    obtain ⟨hq,hW,hl⟩ := ho n (hi hn)
    exact ⟨q n,W n,hq,hW,hl,outside_band hq hW (mem_filter.mp hn).2⟩
  have ht := ray_tail hi P M hx hA hC hD hΔ hΔX hrange hlarge hU
    (fun n hn => hM n (hi hn)) hbad (fun n hn m hm => hp n (hi hn) m (hi hm))
  have hc : 0 ≤ 4 * A * D * shrink A C D := by unfold shrink; positivity
  calc
    _ ≤ _ := ht
    _ ≤ (4 * A * D * shrink A C D) * ((X : ℝ) / Δ)^3 * ((X : ℝ) / Δ) :=
      mul_le_mul_of_nonneg_left (by linarith only [log_le_sub_one_of_pos hr])
        (mul_nonneg hc (pow_nonneg hr.le _))
    _ = 4 * A * D * shrink A C D * ((X : ℝ) / Δ)^4 := by ring
    _ ≤ 4 * A * D * shrink A C D * (16 * log X)^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hR _) hc
    _ = _ := by ring

end OddZeta.SingleRow

#lint+ docBlameThm

