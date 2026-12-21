module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientSmallCompact
public import OddZeta.V3.QuotientOffset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientAmplify · v3.0.0

Simultaneously enlarge the offset and the multiplier of the circle
functional. This covers the last scaled differences at orders two and three.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Arch

open Polynomial Finset Filter Topology

variable {s n : ℕ} {a b c : ℝ} {A B : ℕ → ℕ → ℝ} {g : ℕ → ℝ}

/-- The reciprocal amplitude tends to zero independently of the step. -/
theorem shrink {t : ℕ → ℕ} (ht : ∀ i, i ≤ t i) (hg : Tendsto g atTop (𝓝 c)) :
    Tendsto (fun i => g i / ((t i : ℝ) + 1)) atTop (𝓝 0) := by
  have hu : Tendsto t atTop atTop := tendsto_atTop_mono ht tendsto_id
  have hv := hg.mul (scale_limit hu (fun _ => 1))
  simpa only [scale, Nat.cast_add, Nat.cast_one, mul_zero, div_eq_mul_inv] using hv

/-- A common threshold for both amplitude and offset. -/
theorem amplify (hs : 1 < s) (hn : 0 < n) (ha : a ≠ 0) (hb : b ≠ 0)
    (hA : ∀ i, Tendsto (fun h => A h i) atTop (𝓝 (if i = 0 then a else 0)))
    (hB : ∀ i, Tendsto (fun h => B h i) atTop (𝓝 (if i = 0 then b else 0)))
    (hg : Tendsto g atTop (𝓝 c))
    (hC : ∀ h, Odd h → ∑ i ∈ range n, A h i ≠ 0)
    (hD : ∀ h, Odd h → ∑ i ∈ range n, B h i ≠ 0) :
    ∃ L : ℕ, ∀ t ≥ L, ∀ z ≥ L, ∀ h, Odd h →
      ¬ Bad s n (A h) (B h) (spacing z h) (scale z h) (g h / (t+1 : ℝ)) := by
  have hl : ∃ L : ℕ, ∀ t ≥ L, ∀ z ≥ L, ∀ h ≥ L, Odd h →
      ¬ Bad s n (A h) (B h) (spacing z h) (scale z h) (g h / (t+1 : ℝ)) := by
    by_contra! hz
    choose t ht z hz' h hh ho he using hz
    have hh' : Tendsto h atTop atTop := tendsto_atTop_mono hh tendsto_id
    exact no_bad_vanishing (C := A ∘ h) (D := B ∘ h) (h := h) (b := z)
      (A := fun i => if i = 0 then a else 0) (B := fun i => if i = 0 then b else 0)
      hs (fun i => (ho i).pos) (fun i => (hA i).comp hh') (fun i => (hB i).comp hh')
      (shrink ht (hg.comp hh')) (by simp [hn,ha]) (by simp [hn,hb])
      (.inl fun i hi => by simp [hi]) he
  have hf (h : ℕ) : ∃ M : ℕ, ∀ t ≥ M, ∀ z ≥ M, Odd h →
      ¬ Bad s n (A h) (B h) (spacing z h) (scale z h) (g h / (t+1 : ℝ)) := by
    by_cases hh : Odd h
    · by_contra! hz
      choose t ht z hz' _ he using hz
      have hz'' : Tendsto z atTop atTop := tendsto_atTop_mono hz' tendsto_id
      have hu := (scale_limit hz'' (fun _ => h)).const_mul (h : ℝ)
      rw [mul_zero] at hu
      exact no_bad_vanishing (C := fun _ => A h) (D := fun _ => B h)
        (h := fun _ => h) (b := z) hs (fun _ => hh.pos)
        (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds)
        (shrink ht (tendsto_const_nhds (x := g h))) (hC h hh) (hD h hh) (.inr hu) he
    exact ⟨0, fun _ _ _ _ ho => (hh ho).elim⟩
  obtain ⟨L,hL⟩ := hl
  choose M hM using hf
  refine ⟨max L ((range L).sup M), ?_⟩
  intro t ht z hz h hh
  rcases le_or_gt L h with h₁|h₁
  · exact hL t ((le_max_left _ _).trans ht) z ((le_max_left _ _).trans hz) h h₁ hh
  have h₂ : M h ≤ max L ((range L).sup M) :=
    (le_sup (f := M) (mem_range.mpr h₁)).trans (le_max_right _ _)
  exact hM h t (h₂.trans ht) z (h₂.trans hz) hh


end OddZeta.V3.Quotient.Window.Arch

#lint+ docBlameThm
