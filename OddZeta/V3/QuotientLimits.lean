module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientReadout
public import OddZeta.V3.QuotientMoments
public import OddZeta.V3.LerchSeries
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientLimits · v3.0.0

Passage from finite corrected quotient coefficients to the Lerch coordinates of
§8.423. We first prove convergence of every isolated observation, then evaluate
the same fixed finite linear rows on their actual limits.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient

open Polynomial Finset Filter Topology

/-- The residue count tends to infinity for every positive orbit length. -/
theorem count_tendsto {r : ℕ} (hr : 0 < r) (t : ℕ) :
    Tendsto (countTerms r t) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (r * k + t)] with M hm
  exact ((lt_countTerms hr t M k).mpr hm).le

/-- The finite harmonic contribution tends to the actual Riemann zeta value. -/
theorem harmonic_tendsto {s : ℕ} (hs : 1 < s) :
    Tendsto (harmonic ℂ s) atTop (𝓝 (riemannZeta s)) := by
  have hs' : 1 < (s : ℂ).re := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_re]
    exact_mod_cast hs
  have hz : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (s : ℂ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs')
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs']
  unfold harmonic
  simpa only [Function.comp_def, Complex.cpow_natCast] using
    hz.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)

/-- Ordinary partial sums in one residue class converge to the analytic Lerch series. -/
theorem partialPhi_tendsto {r : ℕ} (hr : 0 < r) {c : ℂ} (hc : ‖c‖ < 1) (k t : ℕ) :
    Tendsto (partialPhi c k r t) atTop
      (𝓝 (Lerch.phi c k (((t : ℝ) + 1) / r))) := by
  have ha : 0 < ((t : ℝ) + 1) / r := by positivity
  unfold partialPhi
  simpa only [Lerch.phi, Function.comp_def, Complex.ofReal_div,
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one] using
    (Lerch.summable_phi hc k ha).tendsto_sum_tsum_nat.comp (count_tendsto hr t)

/-- The unscaled finite moments also converge, with the precise diagonal factor. -/
theorem moment_tendsto {r t j s : ℕ} (ht : t < r) (hj : j ≤ s) {c : ℂ} (hc : ‖c‖ < 1) :
    Tendsto (fun M => moment r t j c (input ℂ s M)) atTop
      (𝓝 (Lerch.phi c (s - j) (((t : ℝ) + 1) / r) / (r : ℂ) ^ (s - j))) := by
  have hr : 0 < r := by omega
  have hn : (r : ℂ) ^ (s - j) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hr.ne')
  apply ((partialPhi_tendsto hr hc (s - j) t).div_const ((r : ℂ) ^ (s - j))).congr'
  filter_upwards with M
  rw [← scaled_moment ht hj, mul_div_cancel_left₀ _ hn]

/-- Every reciprocal prime power used in the grid belongs to the open unit disk. -/
theorem prime_disk {p : ℕ} {N : ℕ → ℕ} (hp : Nat.Prime p) (hn : 0 < N p) :
    ‖primePoint ℂ N p‖ < 1 := by
  rw [primePoint, ← inv_pow, norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (Lerch.norm_reciprocal_lt_one hp.one_lt) hn.ne'

variable {ι : Type*} {S : Finset ι} {r d : ι → ℕ} {c : ι → ℂ} {h s : ℕ}

/-- Limiting moment vector with positive shifts, in the normalization before scaling. -/
def gridLimit (S : Finset ι) (r d : ι → ℕ) (c : ι → ℂ) (s : ℕ)
    (x : Σ i : S, Fin (r i) × Fin (d i)) : ℂ :=
  Lerch.phi (c x.1) (s - x.2.2.val) (((x.2.1.val : ℝ) + 1) / r x.1) /
    (r x.1 : ℂ) ^ (s - x.2.2.val)

/-- All finite moments converge jointly, with a separate shift and order per coordinate. -/
theorem gridVector_tendsto (hd : ∀ i ∈ S, d i ≤ s) (hc : ∀ i ∈ S, ‖c i‖ < 1) (r : ι → ℕ) :
    Tendsto (fun M => gridVector S r d c (input ℂ s M)) atTop (𝓝 (gridLimit S r d c s)) := by
  apply tendsto_pi_nhds.mpr
  rintro ⟨⟨i, hi⟩, t, j⟩
  exact moment_tendsto t.isLt (j.isLt.le.trans (hd i hi)) (hc i hi)

/-- Each isolated grid observation converges to a linear form on the unscaled
Lerch vector. The same linear form describes every finite numerator. -/
theorem grid_residual_tendsto (hr : ∀ i ∈ S, 0 < r i) (hc : ∀ i ∈ S, c i ≠ 0)
    (hs : Separated S r c 1) (hd : ∀ i ∈ S, d i ≤ s) (hdisk : ∀ i ∈ S, ‖c i‖ < 1)
    (T : ℂ[X]) (n : ℕ) :
    ∃ L : ((Σ i : S, Fin (r i) × Fin (d i)) → ℂ) →ₗ[ℂ] ℂ,
      (∀ P : ℂ[X], residual (grid S r d c) (T * P) n = L (gridVector S r d c P)) ∧
      Tendsto (fun M => residual (grid S r d c) (T * input ℂ s M) n) atTop
        (𝓝 (L (gridLimit S r d c s))) := by
  classical
  obtain ⟨L, hL⟩ := observation_row (grid_monic hr d c) (gridVector S r d c)
    (grid_vector_zero hr hc hs d) T n
  refine ⟨L, hL, ?_⟩
  simp only [hL]
  exact (L.continuous_of_finiteDimensional.tendsto _).comp (gridVector_tendsto hd hdisk r)

/-- Convergence of the corrected observations with the finite harmonic and circle
parts subtracted at their own truncation, at every origin and step. -/
theorem isolated_tendsto (hr : ∀ i ∈ S, 0 < r i) (hc : ∀ i ∈ S, c i ≠ 0)
    (hs : Separated S r c 1) (hd : ∀ i ∈ S, d i ≤ s) (hdisk : ∀ i ∈ S, ‖c i‖ < 1)
    {B U T : ℂ[X]} (he : B = grid S r d c * U + circle ℂ s * T)
    (K : ℂ[X]) (b h : ℕ) :
    ∃ y : Fin (grid S r d c).natDegree → ℂ,
      Tendsto (fun M => isolated (grid S r d c) K B U s M b h) atTop (𝓝 y) := by
  have ht (j : Fin (grid S r d c).natDegree) :
      ∃ u : ℂ, Tendsto (fun M => isolated (grid S r d c) K B U s M b h j) atTop (𝓝 u) := by
    obtain ⟨L, _, hL⟩ := grid_residual_tendsto hr hc hs hd hdisk T (b + j.val * h)
    refine ⟨L (gridLimit S r d c s), hL.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (b + j.val * h)] with M hm
    dsimp only [isolated]
    rw [channels (circle_monic s) (grid_monic hr d c) (circle_zero s)
      (grid_nonzero hr hc d) he K s M _ hm]
    ring
  choose y hy using ht
  exact ⟨y, tendsto_pi_nhds.mpr hy⟩

/-- The fixed decoding rows read the actual shifts from the first d isolated limits.
The limit vector is obtained here, with no assumption of convergence of the data. -/
theorem limit_readout (hr : ∀ i ∈ S, 0 < r i) (hc : ∀ i ∈ S, c i ≠ 0)
    (hd : 0 < ∑ i ∈ S, r i * d i) (hh : 0 < h) (hs : Separated S r c h)
    (hs1 : Separated S r c 1) (hcop : ∀ i ∈ S, h.Coprime (r i))
    (hk : ∀ i ∈ S, d i ≤ s) (hdisk : ∀ i ∈ S, ‖c i‖ < 1) (b : ℕ) {B U T V : ℂ[X]}
    (he : B = grid S r d c * U + circle ℂ s * T) (hv : grid S r d c ∣ V * T - 1)
    (K : ℂ[X]) :
    ∃ y : Fin (grid S r d c).natDegree → ℂ,
      Tendsto (fun M => isolated (grid S r d c) K B U s M b h) atTop (𝓝 y) ∧
      ∀ i ∈ S, ∀ t < r i, ∀ j < d i,
        lerchRow hr hc hd hh hs hcop b s V i t j y =
          Lerch.phi (c i) (s - j) (((t : ℝ) + 1) / r i) := by
  obtain ⟨y, hy⟩ := isolated_tendsto hr hc hs1 hk hdisk he K b h
  refine ⟨y, hy, ?_⟩
  intro i hi t ht j hj
  let L := lerchRow hr hc hd hh hs hcop b s V i t j
  apply tendsto_nhds_unique ((L.continuous_of_finiteDimensional.tendsto y).comp hy)
  apply (partialPhi_tendsto (hr i hi) (hdisk i hi) (s - j) t).congr'
  filter_upwards [eventually_ge_atTop (b + ((∑ i ∈ S, r i * d i) - 1) * h)] with M hm
  exact (lerchRow_exact hr hc hd hh hs hcop b s M he hv K hm hi ht hj
    (hj.le.trans (hk i hi))).symm

end OddZeta.V3.Quotient

#lint+ docBlameThm
