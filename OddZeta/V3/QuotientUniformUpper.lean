module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientResolveAll
public import OddZeta.V3.QuotientTranslate
public import OddZeta.V3.QuotientTailoredUpper
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientUniformUpper · v3.0.0

One rational multiplier, independent of origin and step, using d+s+2
actual quotient coefficients. The existence proof works over the reals,
while the multiplier and every reconstruction row are rational.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window

open Polynomial Finset Filter Topology EulerWindow

open Arch

variable {ι : Type*} {S : Finset ι} {r d : ι → ℕ} {x : ι → ℚ} {s : ℕ}

/-- The harmonic scale has a finite limit as the step goes to infinity,
also when K(1) vanishes. -/
theorem weight_limit (hx : ∀ i ∈ S, ‖(x i : ℂ)‖ < 1) (r d : ι → ℕ)
    (s : ℕ) (K : ℚ[X]) :
    Tendsto (fun h => (weight s (gridWeights S r d x h) K : ℝ)) atTop
      (𝓝 ((K.eval 1 * (ratio s)⁻¹ : ℚ) : ℝ)) := by
  simpa only [weight, Rat.cast_mul, one_mul] using
    (((constant_tap hx r d).mul_const ((K.eval 1 : ℚ) : ℝ)).mul_const
      (((ratio s)⁻¹ : ℚ) : ℝ))

/-- Uniform recovery over ℚ on every separated grid in the strict unit disk.
The quantifier on B precedes both the origin b and the positive odd step h. -/
theorem uniform_upper (hs : 4 ≤ s) (hr : ∀ i ∈ S, 0 < r i)
    (hx : ∀ i ∈ S, x i ≠ 0) (hd : 0 < ∑ i ∈ S, r i * d i)
    (hs1 : Separated S r x 1) (hk : ∀ i ∈ S, d i ≤ s)
    (hdisk : ∀ i ∈ S, ‖(x i : ℂ)‖ < 1) (K : ℚ[X]) :
    let D := circle ℚ s * grid S r d x
    ∃ B : ℚ[X], B.natDegree < D.natDegree ∧ ∀ b h : ℕ, Odd h →
      Separated S r x h → (∀ i ∈ S, h.Coprime (r i)) →
      ∃ Y : ℕ → ℂ, Actual D K B s b h Y ∧
        Targets (generated Y (s + (∑ i ∈ S, r i * d i) + 2)) S r d x s := by
  intro D
  let H := grid S r d x
  let W := gridWeights S r d x
  let P := fun h => (W h).reverse
  let n := (∑ i ∈ S, r i * d i) + 1
  have hs' : 0 < s := by omega
  have hs₁ : 1 < s := by omega
  obtain ⟨q, L, hgood⟩ := grid_offset hs hr hdisk d (weight_limit hdisk r d s K)
  obtain ⟨U, hu, he⟩ := sweep_samples hs' hr hx hd q L K
  refine ⟨H*U+circle ℚ s, hu, ?_⟩
  intro b h hh hsep hcop
  obtain ⟨Y, ha⟩ := actual_exists hr hx hs1 hk hdisk hs₁ K U b h
  refine ⟨Y, ha, ?_⟩
  let E := generated Y (s + (∑ i ∈ S, r i * d i) + 2)
  let μ := weight s (W h) K
  have hy (k : ℕ) (hk' : k < (s+1) + (W h).natDegree + 1) : Y k ∈ E := by
    unfold W at hk'
    rw [grid_order hr] at hk'
    exact sample_mem Y (by omega)
  have hv (j : ℕ) (hj : j < s+2) :
      Visible E fun M => signal hs' q μ P n (L+1+b) h j (slots s M) :=
    ha.linear_visible hs₁ hy (show j ≤ s+1 by omega)
      (sweep hs' q P n (L+1+b) h j) (he b h j)
  obtain ⟨T, hT⟩ := Arch.decode hs' hh (hgood (L+1+b) (by omega) h hh)
  obtain ⟨hp,hc⟩ := resolve_all hs₁ hs' T hT hv
  exact interior_targets hr hx hd hh.pos hsep hs1 hcop hk hdisk hs₁ ha
    (fun j hj => sample_mem Y (by omega)) hp hc


end OddZeta.V3.Quotient.Window

#lint+ docBlameThm
