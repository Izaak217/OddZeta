module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientLimits
public import OddZeta.V3.QuotientAlternating
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientCircle · v3.0.0

The two circular residue sequences, their order-one endpoints and all actual
coefficient limits. The top harmonic term converges separately with its original
positive sign. Neither convergence nor any independence of periods is assumed.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient

open Polynomial Finset Filter Topology

/-- Convergence of the ordinary finite sums with precisely m terms. -/
theorem ordinary_tendsto {k : ℕ} (hk : 1 < k) :
    Tendsto (fun m => (ordinaryPartial k m : ℂ)) atTop (𝓝 (riemannZeta k)) := by
  apply (harmonic_tendsto hk).comp (tendsto_sub_atTop_nat 1) |>.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  simp only [Function.comp_apply, harmonic, ordinaryPartial, Nat.sub_add_cancel hm,
    Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_natCast]

/-- In orders above one, the alternating harmonic value is the indicated multiple
of the ordinary zeta value. This step is performed on limits, after even truncation. -/
theorem eta_gt_one {k : ℕ} (hk : 1 < k) :
    (eta k : ℂ) = (1 - 2 / (2 : ℂ) ^ k) * riemannZeta k := by
  have ha := (Complex.continuous_ofReal.tendsto _).comp
    ((alternating_tendsto (a := 1) (b := 1) (by decide) (by decide)
      (Nat.zero_lt_of_lt hk)).comp twice_tendsto)
  have hz := ordinary_tendsto hk
  rw [sub_mul, one_mul]
  apply tendsto_nhds_unique ha
  apply ((hz.comp twice_tendsto).sub (hz.const_mul (2 / (2 : ℂ) ^ k))).congr'
  filter_upwards with m
  simp only [Function.comp_apply, eta_even, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]

/-- Explicit limit vector with beta in the odd residue class and scaled eta in the even one. -/
def circleLimit (s : ℕ) (x : Fin 2 × Fin s) : ℂ :=
  if x.1.val = 0 then beta (s - x.2.val) else
    (eta (s - x.2.val) : ℂ) / (2 : ℂ) ^ (s - x.2.val)

/-- Both residue classes in one exact finite identity. The truncations of the two
alternating series can differ by one, according to the parity of M. -/
theorem circle_moment {t j s : ℕ} (ht : t < 2) (hj : j < s) (M : ℕ) :
    moment 2 t j (-1 : ℂ) (input ℂ s M) =
      (alternatingPartial 2 (t + 1) (s - j) (countTerms 2 t M) : ℂ) := by
  rw [moment_input ht hj.le, alternatingPartial, Complex.ofReal_sum]
  apply sum_congr rfl
  intro v _
  simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast, Nat.cast_add, Nat.cast_one,
    Nat.cast_mul, add_assoc]

/-- Joint convergence of all circular moments, including the two conditionally
convergent first-order series. -/
theorem circleVector_tendsto (s : ℕ) :
    Tendsto (fun M => orbitVector 2 s (-1 : ℂ) (input ℂ s M)) atTop (𝓝 (circleLimit s)) := by
  apply tendsto_pi_nhds.mpr
  rintro ⟨t, j⟩
  have hk : 0 < s - j.val := Nat.sub_pos_of_lt j.isLt
  have ht : (alternatingValue 2 (t.val + 1) (s - j.val) : ℂ) = circleLimit s (t, j) := by
    unfold circleLimit
    dsimp only
    split
    · next he => rw [he]; rfl
    · next he =>
      have ht' : t.val = 1 := by omega
      rw [ht', show 1 + 1 = 2 from rfl, circle_eta hk, Complex.ofReal_div,
        Complex.ofReal_pow, Complex.ofReal_ofNat]
  rw [← ht]
  apply ((Complex.continuous_ofReal.tendsto _).comp
    ((alternating_tendsto (by decide : 0 < 2) (Nat.succ_pos t.val) hk).comp
      (count_tendsto (by decide : 0 < 2) t.val))).congr'
  filter_upwards with M
  exact (circle_moment t.isLt j.isLt M).symm

/-- One circular residual observation, with identical coefficients at finite
truncation and in the limit. -/
theorem circle_residual_tendsto (U : ℂ[X]) (s n : ℕ) :
    ∃ L : (Fin 2 × Fin s → ℂ) →ₗ[ℂ] ℂ,
      (∀ P : ℂ[X], residual (circle ℂ s) (U * P) n = L (orbitVector 2 s (-1) P)) ∧
      Tendsto (fun M => residual (circle ℂ s) (U * input ℂ s M) n) atTop
        (𝓝 (L (circleLimit s))) := by
  obtain ⟨L, hL⟩ := observation_row (circle_monic s) (orbitVector 2 s (-1 : ℂ))
    (orbit_vector_zero (by decide : 0 < 2) (by norm_num : (-1 : ℂ) ≠ 0) s) U n
  refine ⟨L, hL, ?_⟩
  simp only [hL]
  exact (L.continuous_of_finiteDimensional.tendsto _).comp (circleVector_tendsto s)

variable {ι : Type*} {S : Finset ι} {r d : ι → ℕ} {c : ι → ℂ} {s : ℕ}

/-- Actual limit of an arbitrary uncorrected quotient coefficient. The two fixed
linear forms exist over the coefficient field by the complete moment description. -/
theorem sample_limit (hr : ∀ i ∈ S, 0 < r i) (hc : ∀ i ∈ S, c i ≠ 0)
    (hsep : Separated S r c 1) (hd : ∀ i ∈ S, d i ≤ s) (hdisk : ∀ i ∈ S, ‖c i‖ < 1)
    (hs : 1 < s) {B U T : ℂ[X]} (he : B = grid S r d c * U + circle ℂ s * T)
    (K : ℂ[X]) (n : ℕ) :
    let D := circle ℂ s * grid S r d c
    ∃ L : (Fin 2 × Fin s → ℂ) →ₗ[ℂ] ℂ,
    ∃ R : ((Σ i : S, Fin (r i) × Fin (d i)) → ℂ) →ₗ[ℂ] ℂ,
      Tendsto (fun M => (samplePolynomial D K B s M).coeff n) atTop
        (𝓝 (knownPrefix D K B s n + (K.eval 1 * riemannZeta s +
            (L (circleLimit s) + R (gridLimit S r d c s))))) := by
  intro D
  obtain ⟨L, _, hL⟩ := circle_residual_tendsto U s n
  obtain ⟨R, _, hR⟩ := grid_residual_tendsto hr hc hsep hd hdisk T n
  refine ⟨L, R, ?_⟩
  apply (((harmonic_tendsto hs).const_mul (K.eval 1) |>.add (hL.add hR)).const_add
    (knownPrefix D K B s n)).congr'
  filter_upwards [eventually_ge_atTop n] with M hm
  have hE := channels (circle_monic s) (grid_monic hr d c) (circle_zero s)
    (grid_nonzero hr hc d) he K s M n hm
  rw [← hE, corrected]
  unfold D
  ring

/-- The limit of a complete filtered window is harmonic plus circular. This is
an identity for arbitrary K, with no condition that K(1) vanish. -/
theorem filtered_limit (hr : ∀ i ∈ S, 0 < r i) (hc : ∀ i ∈ S, c i ≠ 0)
    (hd : 0 < ∑ i ∈ S, r i * d i) (hs : 1 < s) {B U T : ℂ[X]}
    (he : B = grid S r d c * U + circle ℂ s * T) (K : ℂ[X]) (b h : ℕ) :
    let W := gridWeights S r d c h
    let D := circle ℂ s * grid S r d c
    ∃ L : (Fin 2 × Fin s → ℂ) →ₗ[ℂ] ℂ,
      Tendsto (fun M => window W (corrected D K B s M) b h) atTop
        (𝓝 (W.eval 1 * (K.eval 1 * riemannZeta s) + L (circleLimit s))) := by
  intro W D
  have hj : 0 < (circle ℂ s).natDegree := by
    rw [circle, natDegree_pow, natDegree_X_pow_sub_C]
    omega
  obtain ⟨L, _, hL⟩ := circle_residual_tendsto (W.comp (X ^ h) * U) s
    (b + W.natDegree * h)
  refine ⟨L, ?_⟩
  apply ((((harmonic_tendsto hs).const_mul (K.eval 1)).const_mul (W.eval 1)).add hL).congr'
  filter_upwards [eventually_ge_atTop (b + W.natDegree * h)] with M hm
  have hf := filtered (circle_monic s) (grid_monic hr d c) (circle_zero s)
    (grid_nonzero hr hc d) (by rwa [grid_degree hr]) he (grid_divides S r d c h) K s M b hm
  rw [window_residual (circle_monic s) (circle_zero s) hj, ← mul_assoc _ U] at hf
  exact hf.symm

end OddZeta.V3.Quotient

#lint+ docBlameThm
