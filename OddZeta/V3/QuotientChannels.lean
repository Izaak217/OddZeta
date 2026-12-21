module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientSampling
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientChannels · v3.0.0

The single division with factors X−1, J and H. The unfiltered equality holds
pointwise, while the filtered equality assumes a common truncation covering the
whole window. The inverse on the isolated interior channel is a linear operation
over the original field. All harmonic and circle corrections remain finite.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient

open Polynomial Finset

variable {F : Type*} [Field F] {J H : F[X]}

/-- Removal of a common polynomial factor in a Taylor coefficient at zero. -/
theorem origin_cancel (hJ : J.coeff 0 ≠ 0) (hH : H.coeff 0 ≠ 0) (P : F[X]) (n : ℕ) :
    origin (J * H) (H * P) n = origin J P n := by
  have hj := PowerSeries.inv_mul_cancel (J : PowerSeries F) (by rwa [constantCoeff_coe])
  have h := PowerSeries.mul_inv_cancel (↑(J * H) : PowerSeries F)
    (by rw [constantCoeff_coe, mul_coeff_zero]; exact mul_ne_zero hJ hH)
  unfold origin
  apply congrArg (PowerSeries.coeff n)
  calc
    _ = ↑P * (J : PowerSeries F)⁻¹ * (↑(J * H) * (↑(J * H) : PowerSeries F)⁻¹) := by
      rw [Polynomial.coe_mul, Polynomial.coe_mul]
      calc
        _ = (J : PowerSeries F)⁻¹ * ↑J *
            (↑H * ↑P * ((J : PowerSeries F) * ↑H)⁻¹) := by rw [hj, one_mul]
        _ = _ := by ring
    _ = _ := by rw [h, mul_one]

/-- Exact additivity of the two reduced fractions, even for high-degree numerators. -/
theorem residual_split (hJ : J.Monic) (hH : H.Monic) (hj : J.coeff 0 ≠ 0)
    (hh : H.coeff 0 ≠ 0) (P Q : F[X]) (n : ℕ) :
    residual (J * H) (H * P + J * Q) n = residual J P n + residual H Q n := by
  have he : ∀ U V : F[X], origin (J * H) (U + V) n =
      origin (J * H) U n + origin (J * H) V n := by
    intro U V
    rw [origin, origin, origin, Polynomial.coe_add, add_mul, map_add]
  unfold residual
  rw [(split_division hJ hH P Q).2, he, origin_cancel hj hh, mul_comm J H,
    origin_cancel hh hj, neg_add]

/-- Bézout gives a decomposition of the prescribed polynomial into two channels. -/
theorem channels_exist (hcop : IsCoprime J H) (B : F[X]) :
    ∃ U T : F[X], B = H * U + J * T := by
  obtain ⟨a, b, hab⟩ := hcop
  exact ⟨b * B, a * B, by
    calc
      _ = (a * J + b * H) * B := by rw [hab, one_mul]
      _ = _ := by ring⟩

/-- An invertible B gives an invertible interior multiplier T modulo H. -/
theorem channel_inverse {B U T : F[X]} (he : B = H * U + J * T) (hb : IsCoprime B H) :
    ∃ V : F[X], H ∣ V * T - 1 := by
  obtain ⟨a, b, hab⟩ := hb
  rw [he] at hab
  exact ⟨a * J, -(a * U + b), by rw [← hab]; ring⟩

/-- Observed coefficient of the actual quotient after its known Taylor prefix. -/
def corrected (D K B : F[X]) (s M n : ℕ) : F :=
  (samplePolynomial D K B s M).coeff n - knownPrefix D K B s n

/-- Exact decomposition of the finite experiment, including the original K term. -/
theorem channels (hJ : J.Monic) (hH : H.Monic) (hj : J.coeff 0 ≠ 0)
    (hh : H.coeff 0 ≠ 0) {B U T : F[X]} (he : B = H * U + J * T)
    (K : F[X]) (s M n : ℕ) (hn : n ≤ M) :
    corrected (J * H) K B s M n = K.eval 1 * harmonic F s M +
      (residual J (U * input F s M) n + residual H (T * input F s M) n) := by
  have h0 : (J * H).coeff 0 ≠ 0 := by rw [mul_coeff_zero]; exact mul_ne_zero hj hh
  rw [corrected, finite_sample (hJ.mul hH) h0 _ _ _ _ _ hn, he, add_mul, mul_assoc H,
    mul_assoc J, residual_split hJ hH hj hh]

/-- Equality through the last index is enough for substitution into the window. -/
theorem window_congr (W : F[X]) (b h : ℕ) {x y : ℕ → F}
    (he : ∀ n ≤ b + W.natDegree * h, x n = y n) : window W x b h = window W y b h := by
  apply sum_congr rfl
  intro i _
  rw [he _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)]

/-- Filtering a finite quotient leaves the prescribed harmonic channel and the
filtered circle residue. The formula also works for a nonminimal filter. -/
theorem filtered (hJ : J.Monic) (hH : H.Monic) (hj : J.coeff 0 ≠ 0)
    (hh : H.coeff 0 ≠ 0) (hd : 0 < H.natDegree) {B U T : F[X]}
    (he : B = H * U + J * T) {W : F[X]} {h : ℕ} (ha : H ∣ W.comp (X ^ h))
    (K : F[X]) (s M b : ℕ) (hm : b + W.natDegree * h ≤ M) :
    window W (corrected (J * H) K B s M) b h =
      W.eval 1 * (K.eval 1 * harmonic F s M) +
        window W (residual J (U * input F s M)) b h := by
  rw [window_congr W b h (y := fun n => K.eval 1 * harmonic F s M +
    (residual J (U * input F s M) n + residual H (T * input F s M) n))
    (fun n hn => channels hJ hH hj hh he K s M n (hn.trans hm)),
    window_add, window_const, window_add,
    (annihilator_iff hH hh hd W b h).mpr ha, add_zero]

/-- Circle denominator, written in the same binomial form as the interior grid. -/
def circle (F : Type*) [Field F] (s : ℕ) : F[X] := (X ^ 2 - C (-1)) ^ s

/-- Agreement with the denominator used in the original note. -/
theorem circle_eq (s : ℕ) : circle F s = (1 + X ^ 2 : F[X]) ^ s := by
  rw [circle, map_neg, map_one, sub_neg_eq_add, add_comm]

/-- The circle factor is always monic. -/
theorem circle_monic (s : ℕ) : (circle F s).Monic := (monic_X_pow_sub_C _ (by decide : 2 ≠ 0)).pow _

/-- The circle factor is a unit at zero, including at s=0. -/
theorem circle_zero (s : ℕ) : (circle F s).coeff 0 ≠ 0 := by
  simp [circle_eq, coeff_zero_eq_eval_zero]

variable {ι : Type*} {S : Finset ι} {r d : ι → ℕ} {c : ι → F} {h : ℕ}

/-- Elementary orbit separation gives coprimality of the two denominators. -/
theorem circle_coprime (hs : ∀ i ∈ S, c i ^ 2 ≠ (-1 : F) ^ r i) (s : ℕ) (d : ι → ℕ) :
    IsCoprime (circle F s) (grid S r d c) :=
  IsCoprime.prod_right (fun i hi => (orbit_coprime (hs i hi)).pow)

/-- The factor multiplying the harmonic term is the product evaluated at shift one. -/
theorem weights_one (S : Finset ι) (r d : ι → ℕ) (c : ι → F) (h : ℕ) :
    (gridWeights S r d c h).eval 1 = ∏ i ∈ S, (1 - c i ^ h) ^ d i := by
  simp [gridWeights, grid, eval_prod]

/-- A single pair of channel polynomials works for all finite windows of the
original quotient. The window uses the forward product from the shift note. -/
theorem finite_grid (hr : ∀ i ∈ S, 0 < r i) (hc : ∀ i ∈ S, c i ≠ 0)
    (hd : 0 < ∑ i ∈ S, r i * d i) (hs : ∀ i ∈ S, c i ^ 2 ≠ (-1 : F) ^ r i)
    (K B : F[X]) (s : ℕ) :
    ∃ U T : F[X], B = grid S r d c * U + circle F s * T ∧
      ∀ b h M : ℕ, b + (∑ i ∈ S, r i * d i) * h ≤ M →
        window (gridWeights S r d c h) (corrected (circle F s * grid S r d c) K B s M) b h =
          (∏ i ∈ S, (1 - c i ^ h) ^ d i) * (K.eval 1 * harmonic F s M) +
            window (gridWeights S r d c h) (residual (circle F s) (U * input F s M)) b h := by
  obtain ⟨U, T, he⟩ := channels_exist (circle_coprime hs s d) B
  refine ⟨U, T, he, ?_⟩
  intro b h M hm
  rw [← weights_one S r]
  exact filtered (circle_monic s) (grid_monic hr d c) (circle_zero s) (grid_nonzero hr hc d)
    (by rwa [grid_degree hr]) he (grid_divides S r d c h) K s M b (by rwa [grid_order hr])

/-- After the isolated grid sequence is known, inversion gives the input class
itself. All operations are over F and take place before passing to any limit. -/
theorem recover_class [CharZero F] (hr : ∀ i ∈ S, 0 < r i) (hc : ∀ i ∈ S, c i ≠ 0)
    (hd : 0 < ∑ i ∈ S, r i * d i) (hh : 0 < h) (hs : Separated S r c h)
    (hcop : ∀ i ∈ S, h.Coprime (r i)) (b : ℕ) {V T : F[X]}
    (hv : grid S r d c ∣ V * T - 1) (P : F[X]) :
    (V * ((gridEquiv hr hc hd hh hs hcop b).symm
      (fun j => residual (grid S r d c) (T * P) (b + j.val * h))).val) %ₘ grid S r d c =
        P %ₘ grid S r d c := by
  let H := grid S r d c
  have hH : H.Monic := grid_monic hr d c
  let A : degreeLT F H.natDegree :=
    ⟨(T * P) %ₘ H, mem_degreeLT.mpr ((degree_modByMonic_lt _ hH).trans_le degree_le_natDegree)⟩
  have he : (fun j : Fin H.natDegree => residual H (T * P) (b + j.val * h)) =
      gridEquiv hr hc hd hh hs hcop b A := by
    funext j
    change residual H (T * P) _ = residual H ((T * P) %ₘ H) _
    apply residual_congr hH
    rw [modByMonic_eq_sub_mul_div, sub_sub_cancel]
    exact dvd_mul_right _ _
  rw [he, LinearEquiv.symm_apply_apply]
  change (V * ((T * P) %ₘ H)) %ₘ H = P %ₘ H
  rw [← reduce_right hH]
  apply modByMonic_eq_of_dvd_sub hH
  simpa only [sub_mul, one_mul, mul_assoc] using dvd_mul_of_dvd_left hv P

end OddZeta.V3.Quotient

#lint+ docBlameThm
