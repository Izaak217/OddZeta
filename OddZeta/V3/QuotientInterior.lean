module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientResolve
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientInterior · v3.0.0

Read out the full interior grid and the named circle targets after
solving the circle subsystem. Both upper bounds use the same subtraction.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window

open Polynomial Finset Filter Topology EulerWindow

variable {E : Subfield ℂ}

variable {ι : Type*} {S : Finset ι} {r d : ι → ℕ} {x : ι → ℚ}
variable {s b h : ℕ} {K U : ℚ[X]} {Y : ℕ → ℂ}

/-- The complete conductor-four and Tate list, including both parities. -/
def CircleTargets (E : Subfield ℂ) (s : ℕ) : Prop :=
  (Real.pi : ℂ) ∈ E ∧ (Real.log 2 : ℂ) ∈ E ∧
  (∀ k, 0 < k → k ≤ s → (beta k : ℂ) ∈ E) ∧
  (∀ k, 1 < k → k ≤ s → riemannZeta k ∈ E)

/-- All requested residue classes and all derivative layers of each interior orbit. -/
def Targets (E : Subfield ℂ) (S : Finset ι) (r d : ι → ℕ) (x : ι → ℚ) (s : ℕ) : Prop :=
  CircleTargets E s ∧ ∀ i ∈ S, ∀ t < r i, ∀ j < d i,
    Lerch.phi (x i : ℂ) (s - j) (((t : ℝ) + 1) / r i) ∈ E

/-- The normalized circle entries give the unscaled beta and zeta values. -/
theorem circle_targets (hs : 1 < s) (hp : (Real.pi : ℂ) ∈ E)
    (hc : ∀ i, circleLimit s i ∈ E) : CircleTargets E s := by
  have he (k : ℕ) (hk : 0 < k) (hks : k ≤ s) :
      (eta k : ℂ) / (2 : ℂ) ^ k ∈ E := by
    have ht := hc (1, ⟨s-k, by omega⟩)
    simpa only [circleLimit, Fin.val_one, one_ne_zero, ite_false,
      show s-(s-k) = k by omega] using ht
  refine ⟨hp, ?_, ?_, ?_⟩
  · have hh := he 1 (by decide) (by omega)
    rw [eta_one, pow_one] at hh
    have htwo : (2 : ℂ) ∈ E := by simp
    simpa only [div_mul_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)] using E.mul_mem hh htwo
  · intro k hk hks
    have ht := hc (0, ⟨s-k, by omega⟩)
    simpa only [circleLimit, Fin.val_zero, ite_true, show s-(s-k) = k by omega] using ht
  intro k hk hks
  apply unscale (ratio_ne_zero hk)
  rw [← eta_ratio hk]
  exact he k (by omega) hks

/-- Existence of the actual, uncorrected coefficient limits for a proper
two-channel multiplier on any progression. -/
theorem actual_exists (hr : ∀ i ∈ S, 0 < r i) (hx : ∀ i ∈ S, x i ≠ 0)
    (hsep : Separated S r x 1) (hd : ∀ i ∈ S, d i ≤ s)
    (hdisk : ∀ i ∈ S, ‖(x i : ℂ)‖ < 1) (hs : 1 < s) (K U : ℚ[X]) (b h : ℕ) :
    ∃ Y, Actual (circle ℚ s * grid S r d x) K (grid S r d x * U + circle ℚ s) s b h Y := by
  let H := grid S r d x
  let J := circle ℚ s
  have he : H * U + J = H * U + J * 1 := by rw [mul_one]
  have ha (j : ℕ) : ∃ y : ℂ, Tendsto
      (fun M => ((samplePolynomial (J * H) K (H * U + J) s M).coeff (b + j*h) : ℂ))
        atTop (𝓝 y) := by
    obtain ⟨_, _, hy⟩ := rational_sample hr hx hsep hd hdisk hs he K (b + j*h)
    exact ⟨_, hy⟩
  choose Y hY using ha
  exact ⟨Y, hY⟩

/-- The first d raw limits, after the now-known harmonic and circle terms
are subtracted, recover every prescribed Lerch value. -/
theorem interior_targets (hr : ∀ i ∈ S, 0 < r i) (hx : ∀ i ∈ S, x i ≠ 0)
    (hd : 0 < ∑ i ∈ S, r i * d i) (hh : 0 < h) (hsep : Separated S r x h)
    (hs1 : Separated S r x 1) (hcop : ∀ i ∈ S, h.Coprime (r i))
    (hk : ∀ i ∈ S, d i ≤ s) (hdisk : ∀ i ∈ S, ‖(x i : ℂ)‖ < 1) (hs : 1 < s)
    (ha : Actual (circle ℚ s * grid S r d x) K (grid S r d x * U + circle ℚ s) s b h Y)
    (hy : ∀ j < ∑ i ∈ S, r i * d i, Y j ∈ E)
    (hp : (Real.pi : ℂ) ∈ E) (hc : ∀ i, circleLimit s i ∈ E) : Targets E S r d x s := by
  let H := grid S r d x
  let J := circle ℚ s
  have he : H * U + J = H * U + J * 1 := by rw [mul_one]
  have hv : H ∣ (1 : ℚ[X]) * 1 - 1 := by simp
  have ht := circle_targets hs hp hc
  obtain ⟨z, hz, hrw⟩ := rational_readout hr hx hd hh hsep hs1 hcop hk hdisk b he hv K
  have hm (j : Fin H.natDegree) : z j ∈ E := by
    obtain ⟨L, hL⟩ := rational_circle U s (b + j.val*h)
    have hl := ((ha.corrected_limit j.val).sub
      ((harmonic_tendsto hs).const_mul ((K.eval 1 : ℚ) : ℂ))).sub hL
    have hje : j.val < ∑ i ∈ S, r i * d i := by
      rw [← grid_degree hr d x]
      exact j.isLt
    have hm := E.sub_mem (E.sub_mem (E.sub_mem (hy _ hje)
      (SubfieldClass.ratCast_mem E (knownPrefix (J*H) K (H*U+J) s (b+j.val*h))))
      (E.mul_mem (SubfieldClass.ratCast_mem E (K.eval 1)) (ht.2.2.2 s hs le_rfl)))
      (liftRow_mem L hc)
    refine Visible.mem ⟨_, hm, ?_⟩ (hz j)
    simpa only [isolated, Rat.cast_sub, Rat.cast_mul, harmonic_cast] using hl
  refine ⟨ht, ?_⟩
  intro i hi t ht' j hj
  rw [← hrw i hi t ht' j hj]
  exact liftRow_mem _ hm


end OddZeta.V3.Quotient.Window

#lint+ docBlameThm
