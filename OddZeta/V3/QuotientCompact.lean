module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientBlockLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientCompact · v3.0.0

Compactness of the normalized spacing and the unit sphere.
The residual constant has one more decay power than required
for the highest divided difference in either block.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Arch

open Polynomial Finset Filter Topology

variable {s n m ε : ℕ} {v : Vector s ℝ} {u a b : ℝ} {A B : ℕ → ℝ}
variable {w : ℕ → Vector s ℝ} {t x g : ℕ → ℝ} {C D : ℕ → ℕ → ℝ}

/-- A block subject to an error in the highest column alone. -/
def Error (n m ε : ℕ) (A B : ℕ → ℝ) (v : Vector s ℝ) (t x g : ℝ) : Prop :=
  ∀ j < m, ‖block n A B v t (2*j+ε)‖ ≤ ‖g‖ * x^(s-1)

/-- A normalized kernel vector would give these two small parity blocks. -/
def Bad (s n : ℕ) (A B : ℕ → ℝ) (t x g : ℝ) : Prop :=
  ∃ v : Vector s ℝ, ‖v‖ = 1 ∧ Free v ∧ Error n (evens s) 0 A B v t x g ∧
    Error n (odds s) 1 (fun i => -B i) A v t x g

/-- The additive harmonic term stays negligible through every required
divided difference. -/
theorem small_of_error (hm : m < s) (he : ∀ l, Error n m ε (C l) (D l) (w l) (t l) (x l) (g l))
    (hx : Tendsto x atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 a))
    (ht : ∀ l, 0 < x l ∧ x l ≤ t l) : Small n m ε C D w t := by
  intro j hj k hk
  have hu := hg.norm.mul (hx.pow (s-1-k))
  rw [zero_pow (by omega : s-1-k ≠ 0), mul_zero] at hu
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ hu
  intro l
  obtain ⟨hx₀, hxt⟩ := ht l
  have ht₀ := hx₀.trans_le hxt
  rw [norm_div, norm_pow, Real.norm_of_nonneg ht₀.le, div_le_iff₀ (pow_pos ht₀ k)]
  apply (he l j hj).trans
  rw [mul_assoc, ← show x l ^ (s-1-k) * x l ^ k = x l ^ (s-1) by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx₀.le hxt _) (pow_nonneg hx₀.le _))
    (norm_nonneg _)

/-- The column restrictions are preserved under limits of vectors. -/
theorem free_limit (hv : Tendsto w atTop (𝓝 v)) (hf : ∀ i, Free (w i)) : Free v := by
  intro j p hp ht
  apply tendsto_nhds_unique (tendsto_pi_nhds.mp hv (j,p))
  simp only [fun i => hf i j p hp ht]
  exact tendsto_const_nhds

/-- A vanishing sequence of both blocks cannot approach a filter with
two nonzero aggregate components and no shifted tap at positive spacing. -/
theorem no_limit (hs : 4 ≤ s) (hn : ∀ i, ‖w i‖ = 1) (hf : ∀ i, Free (w i))
    (hr : ∀ l, Error n (evens s) 0 (C l) (D l) (w l) (t l) (x l) (g l))
    (hr' : ∀ l, Error n (odds s) 1 (fun i => -D l i) (C l) (w l) (t l) (x l) (g l))
    (ha : ∀ i, Tendsto (fun j => C j i) atTop (𝓝 (A i)))
    (hb : ∀ i, Tendsto (fun j => D j i) atTop (𝓝 (B i)))
    (hv : Tendsto w atTop (𝓝 v)) (hu : Tendsto t atTop (𝓝 u))
    (hx : Tendsto x atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 a))
    (ht : ∀ l, 0 < x l ∧ x l ≤ t l) (htu : ∀ l, t l ≤ 1)
    (hA : ∑ i ∈ range n, A i ≠ 0) (hB : ∑ i ∈ range n, B i ≠ 0)
    (hc : 0 < u → ∀ i, i ≠ 0 → A i = 0 ∧ B i = 0) : False := by
  have hs' : 0 < s := by omega
  have h₁ : evens s < s := by unfold evens; omega
  have h₂ : odds s < s := by unfold odds; omega
  have h₃ : ∀ i, t i ≠ 0 := fun i => ((ht i).1.trans_le (ht i).2).ne'
  have he := (small_of_error h₁ hr hx hg ht).hits hs' h₁.le ha hb hv hu h₃ hc
  have ho := (small_of_error h₂ hr' hx hg ht).hits hs' h₂.le
    (A := fun i => -B i) (fun i => (hb i).neg) ha hv hu h₃
    (fun h i hi => ⟨by rw [(hc h i hi).2, neg_zero], (hc h i hi).1⟩)
  rw [sum_neg_distrib] at ho
  have h₀ : 0 ≤ u :=
    ge_of_tendsto hu (Eventually.of_forall fun i => ((ht i).1.trans_le (ht i).2).le)
  have h₄ : u ≤ 1 := le_of_tendsto hu (Eventually.of_forall htu)
  have hz := axis_zero hs (free_limit hv hf) hA hB h₀ h₄ he ho
  have heq : ‖v‖ = 1 := tendsto_nhds_unique hv.norm
    (by simpa only [hn] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))
  rw [hz, norm_zero] at heq
  exact zero_ne_one heq


end OddZeta.V3.Quotient.Window.Arch

#lint+ docBlameThm
