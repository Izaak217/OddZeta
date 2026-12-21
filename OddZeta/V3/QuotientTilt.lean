module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientTaps
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientTilt · v3.0.0

A single rational axis avoids all degeneracies of the rotated filters.
It suffices to avoid a finite set of slopes in an open rational interval.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Arch

open Polynomial Finset Filter Topology

/-- Choice of one nonzero rational slope for all positive steps. -/
theorem tilt {U V : ℕ → ℚ}
    (hu : Tendsto (fun h => (U h : ℝ)) atTop (𝓝 1))
    (hv : Tendsto (fun h => (V h : ℝ)) atTop (𝓝 0))
    (hn : ∀ h, 0 < h → U h ≠ 0 ∨ V h ≠ 0) :
    ∃ q : ℚ, q ≠ 0 ∧ ∀ h, 0 < h → U h - q*V h ≠ 0 ∧ V h + q*U h ≠ 0 := by
  have ht : ∀ᶠ h in atTop, 1/2 < U h ∧ -(1/4) < V h ∧ V h < 1/4 := by
    filter_upwards [(tendsto_order.1 hu).1 _ (by norm_num : (1:ℝ)/2 < 1),
      (tendsto_order.1 hv).1 _ (by norm_num : -(1:ℝ)/4 < 0),
      (tendsto_order.1 hv).2 _ (by norm_num : (0:ℝ) < 1/4)] with h h₁ h₂ h₃
    change (1:ℝ)/2 < U h at h₁
    change -(1:ℝ)/4 < V h at h₂
    change (V h : ℝ) < 1/4 at h₃
    refine ⟨(Rat.cast_lt (K := ℝ)).mp ?_, (Rat.cast_lt (K := ℝ)).mp ?_,
      (Rat.cast_lt (K := ℝ)).mp ?_⟩
    · push_cast; exact h₁
    · push_cast; simpa only [neg_div] using h₂
    push_cast
    exact h₃
  obtain ⟨L, hL⟩ := eventually_atTop.1 ht
  let F := ((range L).image (fun h => U h / V h)) ∪
    ((range L).image (fun h => -V h / U h))
  obtain ⟨q, ⟨hq, hq'⟩, hf⟩ :=
    (Set.Ioo_infinite (by norm_num : (1:ℚ) < 2)).exists_notMem_finset F
  refine ⟨q, by linarith, ?_⟩
  intro h hh
  rcases lt_or_ge h L with h₀|h₀
  · constructor
    · intro he
      have hv' : V h ≠ 0 := by
        intro hz
        exact (hn h hh).elim (fun hne => hne (by simpa [hz] using he)) (fun hne => hne hz)
      apply hf
      exact mem_union_left _ (mem_image.mpr
        ⟨h, mem_range.mpr h₀, (div_eq_iff hv').mpr (sub_eq_zero.mp he)⟩)
    intro he
    have hu' : U h ≠ 0 := by
      intro hz
      exact (hn h hh).elim (fun hne => hne hz) (fun hne => hne (by simpa [hz] using he))
    apply hf
    exact mem_union_right _ (mem_image.mpr
      ⟨h, mem_range.mpr h₀, (div_eq_iff hu').mpr (by linarith)⟩)
  obtain ⟨hu₀, hv₀, hv₁⟩ := hL h h₀
  constructor
  · intro he
    nlinarith [mul_pos (by linarith : 0 < q) (sub_pos.mpr hv₁)]
  intro he
  nlinarith [mul_pos (sub_pos.mpr hq) (by linarith : 0 < U h)]


end OddZeta.V3.Quotient.Window.Arch

#lint+ docBlameThm
