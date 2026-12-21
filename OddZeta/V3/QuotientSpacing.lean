module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientCompact
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientSpacing · v3.0.0

A common offset prevents singularity, simultaneously at every step.
The proof treats fixed and diverging steps separately.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Arch

open Polynomial Finset Filter Topology

variable {s n : ℕ} {a : ℝ} {A B : ℕ → ℝ}
variable {b h : ℕ → ℕ} {g : ℕ → ℝ} {C D : ℕ → ℕ → ℝ}

/-- Normalizing inverse scale for an origin b and a positive step h. -/
def scale (b h : ℕ) : ℝ := (((b+h : ℕ) : ℝ))⁻¹

/-- Normalized step. -/
def spacing (b h : ℕ) : ℝ := h * scale b h

/-- Normalization always gives a step in the compact interval [0,1]. -/
theorem scale_bounds (b : ℕ) {h : ℕ} (hh : 0 < h) :
    0 < scale b h ∧ scale b h ≤ spacing b h ∧ spacing b h ≤ 1 := by
  have ht : (0 : ℝ) < ((b+h : ℕ) : ℝ) := by positivity
  have h₁ : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have h₂ : (h : ℝ) ≤ ((b+h : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left h b
  unfold spacing scale
  exact ⟨inv_pos.mpr ht, le_mul_of_one_le_left (inv_pos.mpr ht).le h₁,
    by rw [← div_eq_mul_inv]; exact (div_le_one ht).mpr h₂⟩

/-- Large origins force the inverse scale to zero for all positive steps. -/
theorem scale_limit (hb : Tendsto b atTop atTop) (h : ℕ → ℕ) :
    Tendsto (fun i => scale (b i) (h i)) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => b i + h i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right (b i) (h i)) hb
  exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)

/-- No sequence of bad windows can have large origins if the filters
converge to a nondegenerate pair of axes. At positive limiting spacing
the limiting filter must have just the single unshifted tap. -/
theorem no_bad_sequence (hs : 4 ≤ s) (hb : Tendsto b atTop atTop)
    (hh : ∀ i, 0 < h i)
    (hc : ∀ i, Tendsto (fun j => C j i) atTop (𝓝 (A i)))
    (hd : ∀ i, Tendsto (fun j => D j i) atTop (𝓝 (B i)))
    (hg : Tendsto g atTop (𝓝 a))
    (hA : ∑ i ∈ range n, A i ≠ 0) (hB : ∑ i ∈ range n, B i ≠ 0)
    (hl : (∀ i, i ≠ 0 → A i = 0 ∧ B i = 0) ∨
      Tendsto (fun i => spacing (b i) (h i)) atTop (𝓝 0))
    (hbad : ∀ i, Bad s n (C i) (D i) (spacing (b i) (h i)) (scale (b i) (h i)) (g i)) :
    False := by
  unfold Bad at hbad
  choose w hw hf hr hr' using hbad
  have hbound := fun i => scale_bounds (b i) (hh i)
  let t (i : ℕ) := spacing (b i) (h i)
  have hm (i : ℕ) : (w i, t i) ∈ Metric.sphere (0 : Vector s ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    exact ⟨Metric.mem_sphere.mpr (by rw [dist_zero_right, hw]),
      (hbound i).1.le.trans (hbound i).2.1, (hbound i).2.2⟩
  obtain ⟨⟨v, u⟩, _, f, hf', hu⟩ :=
    ((isCompact_sphere (0 : Vector s ℝ) 1).prod isCompact_Icc).tendsto_subseq hm
  have ht : Tendsto (fun i => t (f i)) atTop (𝓝 u) := (continuous_snd.tendsto (v,u)).comp hu
  have hv : Tendsto (fun i => w (f i)) atTop (𝓝 v) := (continuous_fst.tendsto (v,u)).comp hu
  have hi := hf'.tendsto_atTop
  apply no_limit hs (fun i => hw (f i)) (fun i => hf (f i))
    (fun i => hr (f i)) (fun i => hr' (f i))
    (C := fun i => C (f i)) (D := fun i => D (f i))
    (fun i => (hc i).comp hi) (fun i => (hd i).comp hi) hv ht
    ((scale_limit hb h).comp hi) (hg.comp hi)
    (fun i => ⟨(hbound (f i)).1, (hbound (f i)).2.1⟩)
    (fun i => (hbound (f i)).2.2) hA hB
  intro hpos
  rcases hl with hl|hl
  · exact hl
  exact (hpos.ne' (tendsto_nhds_unique ht (hl.comp hi))).elim


end OddZeta.V3.Quotient.Window.Arch

#lint+ docBlameThm
