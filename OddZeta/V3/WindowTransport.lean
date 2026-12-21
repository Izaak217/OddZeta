module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientCircle
import Mathlib.Tactic.Ring

/-! # Transporting finite observations to the complex numbers · v3.0.0

Algebraicity of the observing coefficients is essential in the lower
bound. We descend the finite rows first and extend them on monomials.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.EulerWindow

open Polynomial Finset

variable {K : Type} [Field K] (φ : K →+* ℂ)

/-- The inverse of the power series of a regular denominator commutes with
the coefficient map. -/
theorem series_inv {D : K[X]} (h : D.coeff 0 ≠ 0) :
    PowerSeries.map φ (D : PowerSeries K)⁻¹ =
      (PowerSeries.map φ (D : PowerSeries K))⁻¹ := by
  apply left_inv_eq_right_inv
  · rw [← map_mul, PowerSeries.inv_mul_cancel _ (by simpa using h), map_one]
  · apply PowerSeries.mul_inv_cancel
    rw [← Polynomial.polynomial_map_coe, Polynomial.constantCoeff_coe, coeff_map]
    exact (map_ne_zero_iff φ φ.injective).mpr h

/-- The contribution from zero commutes with extension of scalars. -/
theorem origin_map {D : K[X]} (h : D.coeff 0 ≠ 0) (P : K[X]) (n : ℕ) :
    φ (origin D P n) = origin (D.map φ) (P.map φ) n := by
  rw [origin, origin, ← PowerSeries.coeff_map, map_mul, series_inv φ h,
    Polynomial.polynomial_map_coe, Polynomial.polynomial_map_coe]

/-- The fixed quotient residual is defined over the coefficient field. -/
theorem residual_map {D : K[X]} (hD : D.Monic) (h : D.coeff 0 ≠ 0) (P : K[X]) (n : ℕ) :
    φ (residual D P n) = residual (D.map φ) (P.map φ) n := by
  rw [residual, residual, map_neg, origin_map φ h, map_modByMonic φ hD]

/-- Moment on a single geometric basis vector. -/
theorem moment_X_pow (r t j : ℕ) (c : K) (n : ℕ) :
    moment r t j c (X ^ n) = ((n : K) + 1)^j *
      (if n % r = t then c ^ (n/r) else 0) := by
  have hs := select_monomial r t c 1 n
  rw [map_one, one_mul, mul_one] at hs
  rw [moment, LinearMap.comp_apply, euler_power, map_smul, smul_eq_mul, hs]

/-- Scalar extension on all the monomials determining the finite row. -/
theorem moment_embed (r t j : ℕ) (c : K) (n : ℕ) :
    φ (moment r t j c (X ^ n)) = moment r t j (φ c) (X ^ n) := by
  simp only [moment_X_pow, map_mul, map_pow, map_add, map_natCast, map_one,
    apply_ite φ, map_zero]

variable {I : Type} [Fintype I]

/-- Coordinate expansion of a functional over the original field. -/
theorem coordinates (L : (I → K) →ₗ[K] K) :
    ∃ a : I → K, ∀ v, L v = ∑ i, a i * v i := by
  classical
  refine ⟨fun i => L (Pi.single i 1), fun v => ?_⟩
  have h : (∑ i, v i • Pi.single i (1 : K)) = v := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, univ_sum_single]
  conv => lhs; rw [← h]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

/-- A row over the original field extends to an identity on every complex
numerator, including the ones not defined over that field. -/
theorem transport {D : K[X]} (hD : D.Monic) (h : D.coeff 0 ≠ 0)
    (Y : K[X] →ₗ[K] (I → K)) (Z : ℂ[X] →ₗ[ℂ] (I → ℂ))
    (hy : ∀ P, Y P = 0 ↔ D ∣ P) (he : ∀ n : ℕ, ∀ i, φ (Y (X^n) i) = Z (X^n) i)
    (B : K[X]) (n : ℕ) :
    ∃ a : I → K, ∀ P : ℂ[X], residual (D.map φ) (B.map φ * P) n =
      ∑ i, φ (a i) * Z P i := by
  obtain ⟨L, hL⟩ := observation_row hD Y hy B n
  obtain ⟨a, ha⟩ := coordinates L
  have hm (k : ℕ) : residualLinear (D.map φ) n (B.map φ * X^k) =
      ∑ i, φ (a i) * Z (X^k) i := by
    have hh := congrArg φ (hL (X^k))
    rw [residual_map φ hD h, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      ha, map_sum] at hh
    simp only [map_mul, he] at hh
    exact hh
  refine ⟨a, fun P => ?_⟩
  change residualLinear (D.map φ) n (B.map φ * P) = _
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [mul_add, map_add, hp, hq, Pi.add_apply, sum_add_distrib]
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial, C_mul', mul_smul_comm, map_smul, hm, smul_eq_mul, mul_sum,
      map_smul]
    apply sum_congr rfl
    intro i _
    rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]

end OddZeta.V3.Quotient.EulerWindow

#lint+ docBlameThm
