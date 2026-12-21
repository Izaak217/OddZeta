module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientSpacing
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientUniformity · v3.0.0

Uniformity from a single large offset. Fixed steps and steps escaping
to infinity exhaust the possible obstructions.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Arch

open Polynomial Finset Filter Topology

variable {s n : ℕ} {a b c : ℝ} {A B : ℕ → ℕ → ℝ} {g : ℕ → ℝ}

/-- At a fixed step, the translates coalesce and only the two aggregate
components of the filter matter. -/
theorem fixed (hs : 4 ≤ s) {h : ℕ} (hh : 0 < h) {C D : ℕ → ℝ}
    (hA : ∑ i ∈ range n, C i ≠ 0) (hB : ∑ i ∈ range n, D i ≠ 0) (c : ℝ) :
    ∃ L, ∀ b ≥ L, ¬ Bad s n C D (spacing b h) (scale b h) c := by
  by_contra! hz
  choose b hb he using hz
  have hb' : Tendsto b atTop atTop := tendsto_atTop_mono hb tendsto_id
  have ht := (scale_limit hb' (fun _ => h)).const_mul (h : ℝ)
  rw [mul_zero] at ht
  exact no_bad_sequence (C := fun _ => C) (D := fun _ => D) (h := fun _ => h)
    (g := fun _ => c) (a := c) hs hb' (fun _ => hh)
    (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds) tendsto_const_nhds
    hA hB (.inr ht) he

/-- A filter family with an unshifted nondegenerate limit has a common
threshold for all sufficiently large origins and steps. -/
theorem escaping (hs : 4 ≤ s) (hn : 0 < n) (ha : a ≠ 0) (hb : b ≠ 0)
    (hA : ∀ i, Tendsto (fun h => A h i) atTop (𝓝 (if i = 0 then a else 0)))
    (hB : ∀ i, Tendsto (fun h => B h i) atTop (𝓝 (if i = 0 then b else 0)))
    (hg : Tendsto g atTop (𝓝 c)) :
    ∃ L : ℕ, ∀ z ≥ L, ∀ h ≥ L, Odd h →
      ¬ Bad s n (A h) (B h) (spacing z h) (scale z h) (g h) := by
  by_contra! hz
  choose z hz' h hh ho he using hz
  have hz'' : Tendsto z atTop atTop := tendsto_atTop_mono hz' tendsto_id
  have hh' : Tendsto h atTop atTop := tendsto_atTop_mono hh tendsto_id
  exact no_bad_sequence (C := A ∘ h) (D := B ∘ h) (h := h)
    (A := fun i => if i = 0 then a else 0) (B := fun i => if i = 0 then b else 0)
    (g := g ∘ h) hs hz'' (fun i => (ho i).pos)
    (fun i => (hA i).comp hh') (fun i => (hB i).comp hh') (hg.comp hh')
    (by simp [hn,ha]) (by simp [hn,hb])
    (.inl fun i hi => by simp [hi]) he

/-- Single offset preventing a normalized kernel simultaneously for every
origin after it and every positive odd arithmetic step. -/
theorem offset (hs : 4 ≤ s) (hn : 0 < n) (ha : a ≠ 0) (hb : b ≠ 0)
    (hA : ∀ i, Tendsto (fun h => A h i) atTop (𝓝 (if i = 0 then a else 0)))
    (hB : ∀ i, Tendsto (fun h => B h i) atTop (𝓝 (if i = 0 then b else 0)))
    (hg : Tendsto g atTop (𝓝 c))
    (hC : ∀ h, Odd h → ∑ i ∈ range n, A h i ≠ 0)
    (hD : ∀ h, Odd h → ∑ i ∈ range n, B h i ≠ 0) :
    ∃ L : ℕ, ∀ z ≥ L, ∀ h, Odd h →
      ¬ Bad s n (A h) (B h) (spacing z h) (scale z h) (g h) := by
  obtain ⟨L, hL⟩ := escaping hs hn ha hb hA hB hg
  have hf (h : ℕ) : ∃ M, ∀ z ≥ M, Odd h →
      ¬ Bad s n (A h) (B h) (spacing z h) (scale z h) (g h) := by
    by_cases hh : Odd h
    · obtain ⟨M, hM⟩ := fixed hs hh.pos (hC h hh) (hD h hh) (g h)
      exact ⟨M, fun z hz _ => hM z hz⟩
    exact ⟨0, fun _ _ ho => (hh ho).elim⟩
  choose M hM using hf
  refine ⟨max L ((range L).sup M), ?_⟩
  intro z hz h hh
  rcases le_or_gt L h with h₁|h₁
  · exact hL z ((le_max_left _ _).trans hz) h h₁ hh
  exact hM h z ((le_sup (f := M) (mem_range.mpr h₁)).trans ((le_max_right _ _).trans hz)) hh


end OddZeta.V3.Quotient.Window.Arch

#lint+ docBlameThm
