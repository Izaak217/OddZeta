module

import Batteries.Tactic.Lint
public import OddZeta.PolynomialDivision
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! # OddZeta.V3.QuotientFinite · v3.0.0

Uniform quotients §2 and shift windows §§1,3. Work in the polynomial ring throughout
the division. The Taylor prefix is evaluated at the sample index and the two remainders
are retained separately. No degree restriction on the prescribed multiplier is needed.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient

open Polynomial Finset

variable {F : Type*} [Field F]

/-- Input of the original division, with the index shifted down by one. -/
def input (F : Type*) [Field F] (s M : ℕ) : F[X] :=
  ∑ j ∈ range (M + 1), C (1 / ((j : F) + 1) ^ s) * X ^ j

/-- Finite harmonic correction before multiplication by the value of the multiplier at one. -/
def harmonic (F : Type*) [Field F] (s M : ℕ) : F :=
  ∑ j ∈ range (M + 1), 1 / ((j : F) + 1) ^ s

/-- The polynomial at one evaluates to the entire harmonic sum, including the final term. -/
theorem input_one (s M : ℕ) : (input F s M).eval 1 = harmonic F s M := by
  simp [input, harmonic, eval_finsetSum]

/-- Every retained input coefficient, including degree zero. -/
theorem input_coeff (s M i : ℕ) (hi : i ≤ M) :
    (input F s M).coeff i = 1 / ((i : F) + 1) ^ s := by
  simp [input, hi]

/-- Quotient of the single division at truncation M. -/
def samplePolynomial (D K B : F[X]) (s M : ℕ) : F[X] :=
  ((K * D + (X - C 1) * B) * input F s M) /ₘ ((X - C 1) * D)

/-- Both outputs of a division through a product. Coprimality is unnecessary here. -/
theorem split_division {J H : F[X]} (hJ : J.Monic) (hH : H.Monic) (P Q : F[X]) :
    (H * P + J * Q) /ₘ (J * H) = P /ₘ J + Q /ₘ H ∧
    (H * P + J * Q) %ₘ (J * H) = H * (P %ₘ J) + J * (Q %ₘ H) := by
  apply div_modByMonic_unique _ _ (hJ.mul hH)
  constructor
  · calc
      _ = H * (P %ₘ J + J * (P /ₘ J)) + J * (Q %ₘ H + H * (Q /ₘ H)) := by ring
      _ = _ := by rw [modByMonic_add_div, modByMonic_add_div]
  · apply (degree_add_le _ _).trans_lt
    rw [degree_mul, degree_mul, degree_mul]
    exact max_lt (by
      rw [add_comm (degree J)]
      exact WithBot.add_lt_add_left (degree_ne_bot.mpr hH.ne_zero) (degree_modByMonic_lt P hJ))
      (WithBot.add_lt_add_left (degree_ne_bot.mpr hJ.ne_zero) (degree_modByMonic_lt Q hH))

/-- The original quotient and its exact remainder with the prescribed K unchanged. -/
theorem full_division {D : F[X]} (hD : D.Monic) (K B : F[X]) (s M : ℕ) :
    samplePolynomial D K B s M =
      (K * input F s M) /ₘ (X - C 1) + (B * input F s M) /ₘ D ∧
    ((K * D + (X - C 1) * B) * input F s M) %ₘ ((X - C 1) * D) =
      D * C (K.eval 1 * harmonic F s M) + (X - C 1) * ((B * input F s M) %ₘ D) := by
  have e := split_division (monic_X_sub_C 1) hD (K * input F s M) (B * input F s M)
  rw [modByMonic_X_sub_C_eq_C_eval, eval_mul, input_one] at e
  unfold samplePolynomial
  rw [add_mul, mul_comm K D, mul_assoc, mul_assoc]
  exact e

/-- Taylor coefficient of P/D, whenever the denominator is a unit at the origin. -/
def origin (D P : F[X]) (n : ℕ) : F :=
  PowerSeries.coeff n ((P : PowerSeries F) * (D : PowerSeries F)⁻¹)

/-- Contribution of the reduced numerator to a corrected sample. -/
def residual (D P : F[X]) (n : ℕ) : F := -origin D (P %ₘ D) n

/-- Polynomial long division seen in the ring of power series at zero. -/
theorem quotient_coeff {D : F[X]} (h0 : D.coeff 0 ≠ 0) (P : F[X]) (n : ℕ) :
    (P /ₘ D).coeff n = origin D P n + residual D P n := by
  have hu := PowerSeries.mul_inv_cancel (D : PowerSeries F)
    (by rwa [constantCoeff_coe])
  have he : (P : PowerSeries F) * (D : PowerSeries F)⁻¹ =
      (↑(P %ₘ D) : PowerSeries F) * (D : PowerSeries F)⁻¹ + ↑(P /ₘ D) := by
    calc
      _ = (↑(P %ₘ D + D * (P /ₘ D)) : PowerSeries F) * (D : PowerSeries F)⁻¹ := by
        rw [modByMonic_add_div]
      _ = _ := by
        rw [Polynomial.coe_add, Polynomial.coe_mul, add_mul, mul_comm (D : PowerSeries F),
          mul_assoc, hu, mul_one]
  unfold residual origin
  rw [he, map_add, coeff_coe]
  ring

/-- The distinguished factor X-1 contributes positively after prefix subtraction. -/
theorem at_one (P : F[X]) (n : ℕ) :
    (P /ₘ (X - C 1)).coeff n = origin (X - C 1) P n + P.eval 1 := by
  rw [OddZeta.quotient_remainder, origin, Polynomial.coe_sub, coe_X, C_1, Polynomial.coe_one,
    OddZeta.Kernel.Den.origin_negative, mul_neg, map_neg, OddZeta.Kernel.Den.origin_prefix]
  ring

/-- The computable Taylor prefix uses only input coefficients through the observed degree. -/
def knownPrefix (D K B : F[X]) (s n : ℕ) : F :=
  origin (X - C 1) (K * input F s n) n + origin D (B * input F s n) n

/-- Formal stabilization at all M ≥ n, without taking a limit or imposing convergence. -/
theorem origin_stable (D B : F[X]) (s M n : ℕ) (hn : n ≤ M) :
    origin D (B * input F s M) n = origin D (B * input F s n) n := by
  unfold origin
  rw [Polynomial.coe_mul, Polynomial.coe_mul, mul_comm (B : PowerSeries F), mul_assoc,
    mul_comm (B : PowerSeries F) (↑(input F s n)), mul_assoc,
    PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply sum_congr rfl
  intro p hp
  have h : p.1 ≤ n := (Nat.le_add_right _ _).trans_eq (mem_antidiagonal.mp hp)
  rw [coeff_coe, coeff_coe, input_coeff _ _ _ (h.trans hn), input_coeff _ _ _ h]

/-- Finite coefficient identity for every sample, retaining the complete harmonic term. -/
theorem finite_sample {D : F[X]} (hD : D.Monic) (h0 : D.coeff 0 ≠ 0)
    (K B : F[X]) (s M n : ℕ) (hn : n ≤ M) :
    (samplePolynomial D K B s M).coeff n - knownPrefix D K B s n =
      K.eval 1 * harmonic F s M + residual D (B * input F s M) n := by
  rw [(full_division hD K B s M).1, coeff_add, at_one, eval_mul, input_one,
    quotient_coeff h0, origin_stable _ _ _ _ _ hn, origin_stable D B _ _ _ hn, knownPrefix]
  ring

end OddZeta.V3.Quotient

#lint+ docBlameThm
