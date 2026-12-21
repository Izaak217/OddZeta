module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientSmallAxis
public import OddZeta.V3.QuotientSpacing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientSmallCompact · v3.0.0

At the two lowest orders the last divided difference can use the entire
top power. Amplification of the circle rows makes the effective harmonic
coefficient tend to zero, which suffices even for this last difference.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Arch

open Polynomial Finset Filter Topology

variable {s n m ε : ℕ} {A B : ℕ → ℝ} {C D : ℕ → ℕ → ℝ}
variable {w : ℕ → Vector s ℝ} {t x g : ℕ → ℝ} {b h : ℕ → ℕ}

/-- A vanishing harmonic coefficient permits m = s in the scaled
difference estimate. -/
theorem small_of_vanishing (hm : m ≤ s)
    (he : ∀ l, Error n m ε (C l) (D l) (w l) (t l) (x l) (g l))
    (hg : Tendsto g atTop (𝓝 0))
    (ht : ∀ l, 0 < x l ∧ x l ≤ t l ∧ t l ≤ 1) : Small n m ε C D w t := by
  intro j hj k hk
  have hu := hg.norm
  rw [norm_zero] at hu
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ hu
  intro l
  obtain ⟨hx₀, hxt, ht₁⟩ := ht l
  have ht₀ := hx₀.trans_le hxt
  rw [norm_div, norm_pow, Real.norm_of_nonneg ht₀.le, div_le_iff₀ (pow_pos ht₀ k)]
  apply (he l j hj).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (pow_le_pow_left₀ hx₀.le hxt _).trans
    (pow_le_pow_of_le_one ht₀.le ht₁ (by omega))

/-- With arbitrarily large amplification, no sequence of bad windows can
survive at large origins along a convergent family of filters. -/
theorem no_bad_vanishing (hs : 1 < s) (hh : ∀ i, 0 < h i)
    (hc : ∀ i, Tendsto (fun j => C j i) atTop (𝓝 (A i)))
    (hd : ∀ i, Tendsto (fun j => D j i) atTop (𝓝 (B i)))
    (hg : Tendsto g atTop (𝓝 0))
    (hA : ∑ i ∈ range n, A i ≠ 0) (hB : ∑ i ∈ range n, B i ≠ 0)
    (hl : (∀ i, i ≠ 0 → A i = 0 ∧ B i = 0) ∨
      Tendsto (fun i => spacing (b i) (h i)) atTop (𝓝 0))
    (hbad : ∀ i, Bad s n (C i) (D i) (spacing (b i) (h i)) (scale (b i) (h i)) (g i)) :
    False := by
  unfold Bad at hbad
  choose v hv hf hr hr' using hbad
  have hbound := fun i => scale_bounds (b i) (hh i)
  let u (i : ℕ) := spacing (b i) (h i)
  have hm (i : ℕ) : (v i, u i) ∈ Metric.sphere (0 : Vector s ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    exact ⟨Metric.mem_sphere.mpr (by rw [dist_zero_right, hv]),
      (hbound i).1.le.trans (hbound i).2.1, (hbound i).2.2⟩
  obtain ⟨⟨v₀, u₀⟩, hmem, f, hf', hu⟩ :=
    ((isCompact_sphere (0 : Vector s ℝ) 1).prod isCompact_Icc).tendsto_subseq hm
  have ht : Tendsto (fun i => u (f i)) atTop (𝓝 u₀) := (continuous_snd.tendsto _).comp hu
  have hvec : Tendsto (fun i => v (f i)) atTop (𝓝 v₀) := (continuous_fst.tendsto _).comp hu
  have hi := hf'.tendsto_atTop
  have hc₀ : 0 < u₀ → ∀ i, i ≠ 0 → A i = 0 ∧ B i = 0 := by
    intro hpos
    rcases hl with hl|hl
    · exact hl
    exact (hpos.ne' (tendsto_nhds_unique ht (hl.comp hi))).elim
  have h₁ : evens s ≤ s := by unfold evens; omega
  have h₂ : odds s ≤ s := by unfold odds; omega
  have h₃ : ∀ i, u (f i) ≠ 0 := fun i => ((hbound (f i)).1.trans_le (hbound (f i)).2.1).ne'
  have hb : Small n (evens s) 0 (C ∘ f) (D ∘ f) (v ∘ f) (u ∘ f) :=
    small_of_vanishing h₁ (fun i => hr (f i)) (hg.comp hi) (fun i => hbound (f i))
  have hb' : Small n (odds s) 1 (fun l i => -D (f l) i) (C ∘ f) (v ∘ f) (u ∘ f) :=
    small_of_vanishing h₂ (fun i => hr' (f i)) (hg.comp hi) (fun i => hbound (f i))
  have he := hb.hits (by omega) h₁ (A := A) (B := B)
    (fun i => (hc i).comp hi) (fun i => (hd i).comp hi) hvec ht h₃ hc₀
  have ho := hb'.hits (by omega) h₂ (A := fun i => -B i) (B := A)
    (fun i => ((hd i).comp hi).neg) (fun i => (hc i).comp hi) hvec ht h₃
    (fun h i hi => ⟨by rw [(hc₀ h i hi).2, neg_zero], (hc₀ h i hi).1⟩)
  rw [sum_neg_distrib] at ho
  have hz := axis_zero_all hs (free_limit hvec (fun i => hf (f i))) hA hB
    hmem.2.1 hmem.2.2 he ho
  have hn : ‖v₀‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hmem.1
  rw [hz,norm_zero] at hn
  exact zero_ne_one hn


end OddZeta.V3.Quotient.Window.Arch

#lint+ docBlameThm
