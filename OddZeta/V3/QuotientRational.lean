module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientCircle
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientRational · v3.0.0

Run the division, the moment maps and the inverse in ℚ. Only the output numbers
are embedded in ℂ for passage to limits. In particular no complex coefficients
enter the readout from the d isolated limits.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient

open Polynomial Finset Filter Topology

/-- Extend a rational row on a finite product by its actual rational coefficients. -/
def liftRow {I : Type*} [Fintype I] (L : (I → ℚ) →ₗ[ℚ] ℚ) (z : I → ℂ) : ℂ := by
  classical
  exact ∑ i, (L (Pi.single i 1) : ℂ) * z i

/-- The extended row agrees with the given rational functional on rational data. -/
theorem liftRow_cast {I : Type*} [Fintype I] (L : (I → ℚ) →ₗ[ℚ] ℚ) (x : I → ℚ) :
    (L x : ℂ) = liftRow L (fun i => x i) := by
  classical
  have he := congrArg L (pi_eq_sum_univ' x)
  rw [map_sum] at he
  rw [he, Rat.cast_sum, liftRow]
  apply sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, Rat.cast_mul, mul_comm]

/-- Passage to a limit commutes with each fixed rational row. -/
theorem liftRow_tendsto {I : Type*} [Fintype I] (L : (I → ℚ) →ₗ[ℚ] ℚ)
    {x : ℕ → I → ℚ} {z : I → ℂ} (hx : ∀ i, Tendsto (fun m => (x m i : ℂ)) atTop (𝓝 (z i))) :
    Tendsto (fun m => (L (x m) : ℂ)) atTop (𝓝 (liftRow L z)) := by
  classical
  have he : (fun m => (L (x m) : ℂ)) = fun m => liftRow L (fun i => x m i) :=
    funext fun m => liftRow_cast L (x m)
  rw [he]
  unfold liftRow
  apply tendsto_finsetSum
  exact fun i _ => (hx i).const_mul _

/-- Embedding a rational harmonic sum commutes with finite summation. -/
theorem harmonic_cast (s M : ℕ) : (harmonic ℚ s M : ℂ) = harmonic ℂ s M := by
  simp [harmonic]

/-- Embedding a rational shifted sum preserves its indexing. -/
theorem partialPhi_cast (c : ℚ) (k r t M : ℕ) :
    ((partialPhi c k r t M : ℚ) : ℂ) = partialPhi (c : ℂ) k r t M := by
  simp [partialPhi]

/-- The rational Euler coordinates on the input specialize to the complex ones. -/
theorem moment_cast {r t j s : ℕ} (ht : t < r) (hj : j ≤ s) (c : ℚ) (M : ℕ) :
    ((moment r t j c (input ℚ s M) : ℚ) : ℂ) = moment r t j (c : ℂ) (input ℂ s M) := by
  rw [moment_input ht hj, moment_input ht hj]
  simp

/-- A circle observation of a rational numerator is a rational row on the circle
limits, including the conditional order-one terms. -/
theorem rational_circle (U : ℚ[X]) (s n : ℕ) :
    ∃ L : (Fin 2 × Fin s → ℚ) →ₗ[ℚ] ℚ,
      Tendsto (fun M => ((residual (circle ℚ s) (U * input ℚ s M) n : ℚ) : ℂ)) atTop
        (𝓝 (liftRow L (circleLimit s))) := by
  obtain ⟨L, hL⟩ := observation_row (circle_monic s) (orbitVector 2 s (-1 : ℚ))
    (orbit_vector_zero (by decide : 0 < 2) (by norm_num : (-1 : ℚ) ≠ 0) s) U n
  refine ⟨L, ?_⟩
  simp only [hL]
  apply liftRow_tendsto
  intro i
  apply (tendsto_pi_nhds.mp (circleVector_tendsto s) i).congr'
  filter_upwards with M
  have he := (moment_cast i.1.isLt i.2.isLt.le (-1) M).symm
  rw [Rat.cast_neg, Rat.cast_one] at he
  exact he

variable {ι : Type*} {S : Finset ι} {r d : ι → ℕ} {c : ι → ℚ} {s h : ℕ}

/-- Rational observation rows on the complete unscaled interior moment vector. -/
theorem rational_grid (hr : ∀ i ∈ S, 0 < r i) (hc : ∀ i ∈ S, c i ≠ 0)
    (hs : Separated S r c 1) (hd : ∀ i ∈ S, d i ≤ s)
    (hdisk : ∀ i ∈ S, ‖(c i : ℂ)‖ < 1) (T : ℚ[X]) (n : ℕ) :
    ∃ L : ((Σ i : S, Fin (r i) × Fin (d i)) → ℚ) →ₗ[ℚ] ℚ,
      Tendsto (fun M => ((residual (grid S r d c) (T * input ℚ s M) n : ℚ) : ℂ)) atTop
        (𝓝 (liftRow L (gridLimit S r d (fun i => c i) s))) := by
  obtain ⟨L, hL⟩ := observation_row (grid_monic hr d c) (gridVector S r d c)
    (grid_vector_zero hr hc hs d) T n
  refine ⟨L, ?_⟩
  simp only [hL]
  apply liftRow_tendsto
  rintro ⟨⟨i, hi⟩, t, j⟩
  have hj : j.val ≤ s := j.isLt.le.trans (hd i hi)
  apply (moment_tendsto t.isLt hj (hdisk i hi)).congr'
  filter_upwards with M
  exact (moment_cast t.isLt hj (c i) M).symm

/-- The limit of the rational quotient is a sum of its known prefix, positive
harmonic term, a rational circle row and a rational interior row. -/
theorem rational_sample (hr : ∀ i ∈ S, 0 < r i) (hc : ∀ i ∈ S, c i ≠ 0)
    (hsep : Separated S r c 1) (hd : ∀ i ∈ S, d i ≤ s)
    (hdisk : ∀ i ∈ S, ‖(c i : ℂ)‖ < 1) (hs : 1 < s) {B U T : ℚ[X]}
    (he : B = grid S r d c * U + circle ℚ s * T) (K : ℚ[X]) (n : ℕ) :
    let D := circle ℚ s * grid S r d c
    ∃ L : (Fin 2 × Fin s → ℚ) →ₗ[ℚ] ℚ,
    ∃ R : ((Σ i : S, Fin (r i) × Fin (d i)) → ℚ) →ₗ[ℚ] ℚ,
      Tendsto (fun M => (((samplePolynomial D K B s M).coeff n : ℚ) : ℂ)) atTop
        (𝓝 (((knownPrefix D K B s n : ℚ) : ℂ) + (((K.eval 1 : ℚ) : ℂ) * riemannZeta s +
          (liftRow L (circleLimit s) + liftRow R (gridLimit S r d (fun i => c i) s))))) := by
  intro D
  obtain ⟨L, hL⟩ := rational_circle U s n
  obtain ⟨R, hR⟩ := rational_grid hr hc hsep hd hdisk T n
  refine ⟨L, R, ?_⟩
  apply (((harmonic_tendsto hs).const_mul ((K.eval 1 : ℚ) : ℂ) |>.add (hL.add hR)).const_add
    ((knownPrefix D K B s n : ℚ) : ℂ)).congr'
  filter_upwards [eventually_ge_atTop n] with M hm
  have hE := channels (circle_monic s) (grid_monic hr d c) (circle_zero s)
    (grid_nonzero hr hc d) he K s M n hm
  rw [corrected] at hE
  rw [sub_eq_iff_eq_add.mp hE, Rat.cast_add, Rat.cast_add, Rat.cast_mul, Rat.cast_add,
    harmonic_cast]
  exact add_comm _ _

/-- Recovery over ℚ from d isolated limits. The coefficients of the readout row
are independent of the truncation and come from rational linear algebra. -/
theorem rational_readout (hr : ∀ i ∈ S, 0 < r i) (hc : ∀ i ∈ S, c i ≠ 0)
    (hd : 0 < ∑ i ∈ S, r i * d i) (hh : 0 < h) (hs : Separated S r c h)
    (hs1 : Separated S r c 1) (hcop : ∀ i ∈ S, h.Coprime (r i))
    (hk : ∀ i ∈ S, d i ≤ s) (hdisk : ∀ i ∈ S, ‖(c i : ℂ)‖ < 1)
    (b : ℕ) {B U T V : ℚ[X]} (he : B = grid S r d c * U + circle ℚ s * T)
    (hv : grid S r d c ∣ V * T - 1) (K : ℚ[X]) :
    ∃ y : Fin (grid S r d c).natDegree → ℂ,
      (∀ j, Tendsto (fun M => ((isolated (grid S r d c) K B U s M b h j : ℚ) : ℂ)) atTop (𝓝 (y j))) ∧
      ∀ i ∈ S, ∀ t < r i, ∀ j < d i,
        liftRow (lerchRow hr hc hd hh hs hcop b s V i t j) y =
          Lerch.phi (c i : ℂ) (s - j) (((t : ℝ) + 1) / r i) := by
  have htend (j : Fin (grid S r d c).natDegree) :
      ∃ u : ℂ, Tendsto (fun M => ((isolated (grid S r d c) K B U s M b h j : ℚ) : ℂ))
        atTop (𝓝 u) := by
    obtain ⟨L, hL⟩ := rational_grid hr hc hs1 hk hdisk T (b + j.val * h)
    refine ⟨_, hL.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (b + j.val * h)] with M hm
    dsimp only [isolated]
    rw [channels (circle_monic s) (grid_monic hr d c) (circle_zero s)
      (grid_nonzero hr hc d) he K s M _ hm]
    congr 1
    ring
  choose y hy using htend
  refine ⟨y, hy, ?_⟩
  intro i hi t ht j hj
  let L := lerchRow hr hc hd hh hs hcop b s V i t j
  apply tendsto_nhds_unique (liftRow_tendsto L
    (x := fun M => isolated (grid S r d c) K B U s M b h) hy)
  apply (partialPhi_tendsto (hr i hi) (hdisk i hi) (s - j) t).congr'
  filter_upwards [eventually_ge_atTop (b + ((∑ i ∈ S, r i * d i) - 1) * h)] with M hm
  rw [← partialPhi_cast, ← lerchRow_exact hr hc hd hh hs hcop b s M he hv K hm hi ht hj
    (hj.le.trans (hk i hi))]

end OddZeta.V3.Quotient

#lint+ docBlameThm
