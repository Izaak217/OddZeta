module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientRotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientRotated · v3.0.0

Choose one rational leading direction. A change in origin merely
permutes the two nonvanishing components up to signs.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Arch

open Polynomial Finset Filter Topology

variable {P : ℕ → ℚ[X]} {n : ℕ}

/-- The initial direction gives the limiting component pair (1,0). -/
theorem Taps.bases (hp : Taps P) (hn : 0 < n) :
    Tendsto (fun h => (baseA P n h : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun h => (baseB P n h : ℝ)) atTop (𝓝 0) := by
  have hu := tendsto_finsetSum (range n) (fun i _ => hp.left 0 0 i)
  have hv := tendsto_finsetSum (range n) (fun i _ => hp.right 0 0 i)
  have h₁ : axisA 0 0 = 1 := by simp [axisA]
  have h₂ : axisB 0 0 = 0 := by simp [axisB]
  constructor
  · simpa [tapA, h₁, baseA, hn] using hu
  simpa [tapB, h₂, baseB] using hv

/-- Initial angular rotation as an elementary rational linear combination. -/
theorem rotate_base (q : ℚ) (n : ℕ) :
    axisA q n = axisA 0 n - q * axisB 0 n ∧
    axisB q n = axisB 0 n + q * axisA 0 n := by
  unfold axisA axisB
  split <;> constructor <;> ring

/-- Summing the rotated taps agrees with rotating the unmodified components. -/
theorem sums_zero (P : ℕ → ℚ[X]) (n : ℕ) (q : ℚ) (h : ℕ) :
    ∑ i ∈ range n, tapA P q 0 h i = ((baseA P n h - q * baseB P n h : ℚ) : ℝ) ∧
    ∑ i ∈ range n, tapB P q 0 h i = ((baseB P n h + q * baseA P n h : ℚ) : ℝ) := by
  constructor
  · rw [baseA, baseB, mul_sum, ← sum_sub_distrib, Rat.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [tapA, zero_add, (rotate_base q _).1]
    push_cast
    ring
  rw [baseA, baseB, mul_sum, ← sum_add_distrib, Rat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [tapB, zero_add, (rotate_base q _).2]
  push_cast
  ring

/-- One rational angle works for every step and every initial class. -/
theorem choose_axis (hp : Taps P) (hn : 0 < n) (hd : ∀ h, (P h).natDegree < n)
    (hc : ∀ h, 0 < h → ((P h).map (Rat.castHom ℂ)).eval (Complex.I ^ h) ≠ 0) :
    ∃ q : ℚ, q ≠ 0 ∧ ∀ m h, 0 < h →
      (∑ i ∈ range n, tapA P q m h i) ≠ 0 ∧ (∑ i ∈ range n, tapB P q m h i) ≠ 0 := by
  have ht (h : ℕ) (hh : 0 < h) : baseA P n h ≠ 0 ∨ baseB P n h ≠ 0 := by
    by_contra! he
    apply hc h hh
    rw [← components h (hd h), he.1, he.2, Rat.cast_zero, zero_mul, zero_add]
  obtain ⟨hu,hv⟩ := hp.bases hn
  obtain ⟨q,hq,hq'⟩ := tilt hu hv ht
  refine ⟨q,hq,?_⟩
  intro m h hh
  induction m with
  | zero =>
    rw [(sums_zero P n q h).1, (sums_zero P n q h).2]
    exact ⟨by exact_mod_cast (hq' h hh).1, by exact_mod_cast (hq' h hh).2⟩
  | succ m ih =>
    have h₁ (i : ℕ) : tapA P q (m+1) h i = -tapB P q m h i := by
      rw [tapA, tapB, show m+1+i*h = m+i*h+1 by omega, (axes_next q _).1, Rat.cast_neg,
        mul_neg]
    have h₂ (i : ℕ) : tapB P q (m+1) h i = tapA P q m h i := by
      rw [tapA, tapB, show m+1+i*h = m+i*h+1 by omega, (axes_next q _).2]
    simp only [h₁, h₂, sum_neg_distrib, neg_ne_zero]
    exact ih.symm


end OddZeta.V3.Quotient.Window.Arch

#lint+ docBlameThm
