module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreFunctionField
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # OddZeta.V3.LegendrePrincipalDivisor · v3.0.8-a

Explicit chord-and-tangent construction of a rational function `g ∈ K(E_m)ˣ`
from any zero-sum divisor relation in the Weierstrass group `E_m(K)`, together
with its exact algebraic logarithmic derivative, coprime polynomial reduction
`(u + v Y) / w`, and nonvanishing at the branch points `0` and `m`.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Polynomial WeierstrassCurve
open scoped Classical

section PrincipalAlgebra

variable {K : Type*} [Field K]

/-- The Legendre Weierstrass curve `Y² = X(X - 1)(X - m)` over an arbitrary field `K`. -/
def curveK (m : K) : WeierstrassCurve K :=
  ⟨0, -(1 + m), 0, m, 0⟩

/-- Affine model of `curveK m`. -/
abbrev affK (m : K) : WeierstrassCurve.Affine K :=
  (curveK m).toAffine

/-- The affine curve equation of `curveK m` is `y² = (cubicPoly m).eval x`. -/
theorem affK_equation_iff (m x y : K) :
    (affK m).Equation x y ↔ y ^ 2 = (cubicPoly m).eval x := by
  rw [WeierstrassCurve.Affine.equation_iff, cubicPoly_eval]
  simp [affK, curveK]
  constructor <;> intro h <;> linear_combination h

/-- `negY` on `affK m` is simply `-y`. -/
theorem affK_negY (m x y : K) : (affK m).negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, affK, curveK]

/-- The discriminant of `curveK m` is `16 m² (1 - m)²`. -/
theorem curveK_Δ (m : K) : (curveK m).Δ = 16 * m ^ 2 * (1 - m) ^ 2 := by
  unfold curveK WeierstrassCurve.Δ WeierstrassCurve.b₂ WeierstrassCurve.b₄
    WeierstrassCurve.b₆ WeierstrassCurve.b₈
  ring

/-- `curveK m` is elliptic whenever `m ≠ 0` and `m ≠ 1` in characteristic zero. -/
theorem curveK_isElliptic [CharZero K] {m : K} (hm0 : m ≠ 0) (hm1 : m ≠ 1) :
    (curveK m).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [curveK_Δ]
  have h1m : 1 - m ≠ 0 := sub_ne_zero.mpr hm1.symm
  have h16 : (16 : K) ≠ 0 := by norm_num
  exact mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 2 hm0)) (pow_ne_zero 2 h1m)

/-- Standard pole basis element `(Y + y) / (X - x)` in `FunField m`. -/
def poleAt {m : K} (x y : K) : FunField m :=
  (FunField.Y + FunField.ofK y) / (FunField.X - FunField.ofK x)

/-- Pole term attached to a point on `affK m` (`0` at infinity). -/
def poleTerm {m : K} : (affK m).Point → FunField m
  | .zero => 0
  | .some x y _ => poleAt x y

/-- `X - C x` is nonzero in `FunField m`. -/
theorem X_sub_ofK_ne_zero {m : K} (x : K) :
    (FunField.X - FunField.ofK x : FunField m) ≠ 0 := by
  intro h
  have hre : rf (Polynomial.X : K[X]) - rf (Polynomial.C x) = 0 := congrArg FunField.re h
  have hp : (Polynomial.X - Polynomial.C x : K[X]) = 0 := by
    apply IsFractionRing.injective K[X] (RatFunc K)
    rw [map_sub, map_zero]
    exact hre
  exact X_sub_C_ne_zero x hp

/-- Component form of `2 * Y` in `FunField m`. -/
theorem two_mul_Y {m : K} : (2 : FunField m) * FunField.Y = ⟨0, 2⟩ := by
  rw [two_mul]
  apply FunField.ext
  · simp [FunField.Y]
  · simp [FunField.Y, one_add_one_eq_two]

/-- Explicit `logDeriv` of a vertical line `X - x`. -/
theorem logDeriv_vertical {m : K} (x y : K) :
    FunField.logDeriv (FunField.X - FunField.ofK x : FunField m) =
      poleAt x y + poleAt x (-y) := by
  have hD : FunField.Dω (FunField.X - FunField.ofK x : FunField m) = 2 * FunField.Y := by
    rw [two_mul_Y]
    apply FunField.ext
    · simp [FunField.Dω, FunField.X, FunField.ofK, ratDeriv_zero]
    · simp only [FunField.Dω, FunField.sub_re, FunField.X, FunField.ofK,
        ratDeriv_sub, ratDeriv_X, ratDeriv_C, sub_zero, mul_one]
  unfold FunField.logDeriv poleAt
  rw [hD, ← add_div]
  congr 1
  rw [two_mul_Y]
  apply FunField.ext
  · simp only [FunField.add_re, FunField.Y, FunField.ofK, zero_add]
    rw [← rf_add, ← map_add, add_neg_cancel, map_zero, rf_zero]
  · simp only [FunField.add_im, FunField.Y, FunField.ofK, add_zero, one_add_one_eq_two]

/-- The chord/tangent line element `Y - (s X + b)` in `FunField m`. -/
def lineElem {m : K} (s b : K) : FunField m :=
  FunField.Y - FunField.ofRF (rf (Polynomial.C s * Polynomial.X + Polynomial.C b))

/-- A non-vertical line element is nonzero in `FunField m`. -/
theorem lineElem_ne_zero {m : K} (s b : K) : (lineElem (m := m) s b) ≠ 0 := by
  intro h
  have him : (1 : RatFunc K) - 0 = 0 := congrArg FunField.im h
  simp at him

/-- Core algebraic identity: whenever `F(X) - (sX + b)² = (X - x₁)(X - x₂)(X - x₃)`,
the logarithmic derivative of `Y - (sX + b)` is `s + ∑ (Y + (s xᵢ + b)) / (X - xᵢ)`. -/
theorem logDeriv_line_of_factor {m s b x₁ x₂ x₃ : K}
    (hfac : cubicPoly m - (Polynomial.C s * Polynomial.X + Polynomial.C b) ^ 2 =
      (Polynomial.X - Polynomial.C x₁) * (Polynomial.X - Polynomial.C x₂) *
        (Polynomial.X - Polynomial.C x₃)) :
    FunField.logDeriv (lineElem (m := m) s b) =
      FunField.ofK s + poleAt x₁ (s * x₁ + b) + poleAt x₂ (s * x₂ + b) +
        poleAt x₃ (s * x₃ + b) := by
  set ℓ : K[X] := Polynomial.C s * Polynomial.X + Polynomial.C b
  set h : K[X] := (Polynomial.X - Polynomial.C x₁) * (Polynomial.X - Polynomial.C x₂) *
    (Polynomial.X - Polynomial.C x₃)
  have hh_ne : h ≠ 0 := mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero x₁) (X_sub_C_ne_zero x₂))
    (X_sub_C_ne_zero x₃)
  have hF_eq : cubicPoly m = h + ℓ ^ 2 := by linear_combination hfac
  have hℓ' : derivative ℓ = Polynomial.C s := by
    simp [ℓ, derivative_mul, derivative_C, derivative_X]
  have hF' : derivative (cubicPoly m) = derivative h + 2 * Polynomial.C s * ℓ := by
    rw [hF_eq, derivative_add, derivative_pow, hℓ']
    simp only [Nat.cast_ofNat, map_ofNat]
    ring
  have hh' : derivative h =
      (Polynomial.X - Polynomial.C x₂) * (Polynomial.X - Polynomial.C x₃) +
      (Polynomial.X - Polynomial.C x₁) * (Polynomial.X - Polynomial.C x₃) +
      (Polynomial.X - Polynomial.C x₁) * (Polynomial.X - Polynomial.C x₂) := by
    simp only [h, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero]
    ring
  have hre_poly : derivative (cubicPoly m) * ℓ - 2 * Polynomial.C s * cubicPoly m =
      Polynomial.C s * h +
      Polynomial.C (s * x₁ + b) * ((Polynomial.X - Polynomial.C x₂) * (Polynomial.X - Polynomial.C x₃)) +
      Polynomial.C (s * x₂ + b) * ((Polynomial.X - Polynomial.C x₁) * (Polynomial.X - Polynomial.C x₃)) +
      Polynomial.C (s * x₃ + b) * ((Polynomial.X - Polynomial.C x₁) * (Polynomial.X - Polynomial.C x₂)) := by
    rw [hF', hF_eq]
    have hstep : (derivative h + 2 * Polynomial.C s * ℓ) * ℓ - 2 * Polynomial.C s * (h + ℓ ^ 2) =
        derivative h * ℓ - 2 * Polynomial.C s * h := by ring
    rw [hstep, hh']
    simp only [ℓ, h, map_add, map_mul]
    ring
  have him_poly : derivative (cubicPoly m) - 2 * Polynomial.C s * ℓ =
      (Polynomial.X - Polynomial.C x₂) * (Polynomial.X - Polynomial.C x₃) +
      (Polynomial.X - Polynomial.C x₁) * (Polynomial.X - Polynomial.C x₃) +
      (Polynomial.X - Polynomial.C x₁) * (Polynomial.X - Polynomial.C x₂) := by
    rw [hF', ← hh']
    ring
  have hnorm : (lineElem (m := m) s b).norm = -rf h := by
    unfold FunField.norm lineElem
    simp only [FunField.sub_re, FunField.sub_im, FunField.Y, FunField.ofRF, zero_sub, sub_zero,
      one_pow, one_mul, neg_sq]
    change rf ℓ ^ 2 - rf (cubicPoly m) = -rf h
    rw [hF_eq, rf_add h (ℓ ^ 2), show rf (ℓ ^ 2) = rf ℓ ^ 2 from map_pow _ _ _]
    ring
  have hD : FunField.Dω (lineElem (m := m) s b) =
      ⟨rf (derivative (cubicPoly m)), -2 * rf (Polynomial.C s)⟩ := by
    apply FunField.ext
    · simp only [FunField.Dω, lineElem, FunField.sub_im, FunField.Y, FunField.ofRF, sub_zero,
        ratDeriv_one, mul_zero, zero_mul, zero_add, one_mul]
    · change 2 * ratDeriv (0 - rf ℓ) = -2 * rf (Polynomial.C s)
      rw [zero_sub, ratDeriv_neg, ratDeriv_rf, hℓ']
      ring
  have hinv : (lineElem (m := m) s b)⁻¹ = ⟨rf ℓ / rf h, 1 / rf h⟩ := by
    apply FunField.ext
    · rw [FunField.inv_re, hnorm]
      simp only [lineElem, FunField.sub_re, FunField.Y, FunField.ofRF, zero_sub, neg_div_neg_eq]
      rfl
    · rw [FunField.inv_im, hnorm]
      simp only [lineElem, FunField.sub_im, FunField.Y, FunField.ofRF, sub_zero, neg_div_neg_eq]
  have hx1 : rf (Polynomial.X - Polynomial.C x₁) ≠ 0 := rf_ne_zero (X_sub_C_ne_zero x₁)
  have hx2 : rf (Polynomial.X - Polynomial.C x₂) ≠ 0 := rf_ne_zero (X_sub_C_ne_zero x₂)
  have hx3 : rf (Polynomial.X - Polynomial.C x₃) ≠ 0 := rf_ne_zero (X_sub_C_ne_zero x₃)
  have hh0 : rf h ≠ 0 := rf_ne_zero hh_ne
  have hpole_re (x y : K) : (poleAt (m := m) x y).re =
      rf (Polynomial.C y) / rf (Polynomial.X - Polynomial.C x) := by
    have hX : (FunField.X - FunField.ofK x : FunField m).norm =
        rf (Polynomial.X - Polynomial.C x) ^ 2 := by
      simp [FunField.norm, FunField.X, FunField.ofK, map_sub]
    have hne' : rf (Polynomial.X - Polynomial.C x) ≠ 0 := rf_ne_zero (X_sub_C_ne_zero x)
    rw [poleAt, div_eq_mul_inv, FunField.mul_re, FunField.inv_re, FunField.inv_im, hX]
    simp only [FunField.add_re, FunField.add_im, FunField.Y, FunField.X, FunField.ofK,
      FunField.sub_re, FunField.sub_im, zero_add, add_zero, sub_zero, neg_zero, zero_div,
      mul_zero, zero_mul]
    rw [← map_sub]
    field_simp [hne']
  have hpole_im (x y : K) : (poleAt (m := m) x y).im =
      1 / rf (Polynomial.X - Polynomial.C x) := by
    have hX : (FunField.X - FunField.ofK x : FunField m).norm =
        rf (Polynomial.X - Polynomial.C x) ^ 2 := by
      simp [FunField.norm, FunField.X, FunField.ofK, map_sub]
    have hne' : rf (Polynomial.X - Polynomial.C x) ≠ 0 := rf_ne_zero (X_sub_C_ne_zero x)
    rw [poleAt, div_eq_mul_inv, FunField.mul_im, FunField.inv_re, FunField.inv_im, hX]
    simp only [FunField.add_re, FunField.add_im, FunField.Y, FunField.X, FunField.ofK,
      FunField.sub_re, FunField.sub_im, zero_add, add_zero, sub_zero, neg_zero, zero_div,
      mul_zero, one_mul]
    rw [← map_sub]
    field_simp [hne']
  apply FunField.ext
  · rw [FunField.logDeriv, div_eq_mul_inv, hD, hinv]
    simp only [FunField.mul_re, FunField.add_re, FunField.ofK, hpole_re]
    have hre_rf : rf (derivative (cubicPoly m)) * (rf ℓ / rf h) +
        -2 * rf (Polynomial.C s) * (1 / rf h) * cubicRF m =
        rf (derivative (cubicPoly m) * ℓ - 2 * Polynomial.C s * cubicPoly m) / rf h := by
      simp only [map_sub, map_mul, map_ofNat]
      field_simp [hh0]
      ring
    rw [hre_rf, hre_poly]
    simp only [h, map_add, map_mul]
    field_simp [hx1, hx2, hx3]
  · rw [FunField.logDeriv, div_eq_mul_inv, hD, hinv]
    simp only [FunField.mul_im, FunField.add_im, FunField.ofK, hpole_im, zero_add]
    have him_rf : rf (derivative (cubicPoly m)) * (1 / rf h) +
        -2 * rf (Polynomial.C s) * (rf ℓ / rf h) =
        rf (derivative (cubicPoly m) - 2 * Polynomial.C s * ℓ) / rf h := by
      simp only [map_sub, map_mul, map_ofNat]
      field_simp [hh0]
      ring
    rw [him_rf, him_poly]
    simp only [h, map_add, map_mul]
    field_simp [hx1, hx2, hx3]

/-- Factorization of `F(X) - (s(X - x₁) + y₁)²` for the chord or tangent line of `P₁ + P₂`. -/
theorem chord_tangent_factor [CharZero K] {m x₁ y₁ x₂ y₂ : K}
    (heq₁ : (affK m).Equation x₁ y₁) (heq₂ : (affK m).Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (affK m).negY x₂ y₂)) :
    let s := (affK m).slope x₁ x₂ y₁ y₂
    let x₃ := (affK m).addX x₁ x₂ s
    let b := y₁ - s * x₁
    cubicPoly m - (Polynomial.C s * Polynomial.X + Polynomial.C b) ^ 2 =
      (Polynomial.X - Polynomial.C x₁) * (Polynomial.X - Polynomial.C x₂) *
        (Polynomial.X - Polynomial.C x₃) ∧
      s * x₁ + b = y₁ ∧ s * x₂ + b = y₂ ∧
      s * x₃ + b = (affK m).negAddY x₁ x₂ y₁ s := by
  dsimp only
  set s := (affK m).slope x₁ x₂ y₁ y₂
  set x₃ := (affK m).addX x₁ x₂ s
  set b := y₁ - s * x₁
  have hF1 : y₁ ^ 2 = (cubicPoly m).eval x₁ := (affK_equation_iff m x₁ y₁).mp heq₁
  have hF2 : y₂ ^ 2 = (cubicPoly m).eval x₂ := (affK_equation_iff m x₂ y₂).mp heq₂
  have hx3_def : x₃ = s ^ 2 + (1 + m) - x₁ - x₂ := by
    simp [x₃, WeierstrassCurve.Affine.addX, affK, curveK]
    ring
  have hny3 : s * x₃ + b = (affK m).negAddY x₁ x₂ y₁ s := by
    simp [b, WeierstrassCurve.Affine.negAddY, affK, curveK, x₃, WeierstrassCurve.Affine.addX]
    ring
  have hy1_eq : s * x₁ + b = y₁ := by ring
  have hq_deg : cubicPoly m - (Polynomial.C s * Polynomial.X + Polynomial.C b) ^ 2 -
      (Polynomial.X - Polynomial.C x₁) * (Polynomial.X - Polynomial.C x₂) *
        (Polynomial.X - Polynomial.C x₃) =
      Polynomial.C (m - 2 * s * b - (x₁ * x₂ + x₂ * x₃ + x₃ * x₁)) * Polynomial.X +
        Polynomial.C (-b ^ 2 + x₁ * x₂ * x₃) := by
    rw [cubicPoly_eq]
    have hcoeff2 : -(1 + m) - s ^ 2 + (x₁ + x₂ + x₃) = 0 := by rw [hx3_def]; ring
    have hC2 : Polynomial.C (-(1 + m) - s ^ 2 + (x₁ + x₂ + x₃)) = 0 := by
      rw [hcoeff2, map_zero]
    simp only [map_add, map_sub, map_neg, map_pow, map_one] at hC2
    simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]
    linear_combination hC2 * Polynomial.X ^ 2
  set A : K := m - 2 * s * b - (x₁ * x₂ + x₂ * x₃ + x₃ * x₁)
  set B : K := -b ^ 2 + x₁ * x₂ * x₃
  have hq_eval (x : K) :
      (cubicPoly m).eval x - (s * x + b) ^ 2 - (x - x₁) * (x - x₂) * (x - x₃) = A * x + B := by
    have h := congrArg (Polynomial.eval x) hq_deg
    simpa [A, B] using h
  have hq1 : A * x₁ + B = 0 := by
    have h := hq_eval x₁
    rw [hy1_eq, ← hF1] at h
    simpa using h.symm
  by_cases hx : x₁ = x₂
  · subst hx
    have hny : y₁ ≠ -y₂ := by
      intro hy
      apply hxy
      exact ⟨rfl, by rw [affK_negY]; exact hy⟩
    have hy_eq : y₁ = y₂ := by
      have hsq : y₁ ^ 2 = y₂ ^ 2 := hF1.trans hF2.symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact h
      · exact absurd h hny
    have hy1_ne : y₁ ≠ 0 := by
      intro h0
      apply hny
      rw [hy_eq] at h0
      simp [hy_eq, h0]
    have hs_eq : s = (3 * x₁ ^ 2 - 2 * (1 + m) * x₁ + m) / (2 * y₁) := by
      have hslope : (affK m).slope x₁ x₁ y₁ y₂ =
          (3 * x₁ ^ 2 + 2 * (affK m).a₂ * x₁ + (affK m).a₄ - (affK m).a₁ * y₁) /
            (y₁ - (affK m).negY x₁ y₁) :=
        WeierstrassCurve.Affine.slope_of_Y_ne (W := affK m) (x₁ := x₁) (x₂ := x₁)
          (y₁ := y₁) (y₂ := y₂) rfl (by rw [affK_negY]; exact hny)
      change (affK m).slope x₁ x₁ y₁ y₂ = _
      rw [hslope, affK_negY]
      simp only [affK, curveK, sub_neg_eq_add]
      have h2y : 2 * y₁ ≠ 0 := mul_ne_zero two_ne_zero hy1_ne
      have hyy : y₁ + y₁ = 2 * y₁ := by ring
      rw [hyy]
      field_simp [h2y]
      ring
    have hA0 : A = 0 := by
      have hder := congrArg (fun p => (derivative p).eval x₁) hq_deg
      have hL : (derivative (cubicPoly m - (Polynomial.C s * Polynomial.X + Polynomial.C b) ^ 2 -
          (Polynomial.X - Polynomial.C x₁) * (Polynomial.X - Polynomial.C x₁) *
            (Polynomial.X - Polynomial.C x₃))).eval x₁ =
          (3 * x₁ ^ 2 - 2 * (1 + m) * x₁ + m) - 2 * s * y₁ := by
        rw [cubicPoly_eq]
        simp only [derivative_sub, derivative_add, derivative_mul, derivative_pow, derivative_X,
          derivative_C, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_zero, eval_one]
        rw [show s * x₁ + b = y₁ from hy1_eq]
        ring
      have hR : (derivative (Polynomial.C A * Polynomial.X + Polynomial.C B)).eval x₁ = A := by
        simp [derivative_add, derivative_mul, derivative_C, derivative_X]
      rw [hL, hR] at hder
      rw [← hder, hs_eq]
      have h2y : 2 * y₁ ≠ 0 := mul_ne_zero two_ne_zero hy1_ne
      field_simp [h2y]
      ring
    have hB0 : B = 0 := by rw [hA0, zero_mul, zero_add] at hq1; exact hq1
    refine ⟨?_, hy1_eq, by rw [← hy_eq, hy1_eq], hny3⟩
    have hz : cubicPoly m - (Polynomial.C s * Polynomial.X + Polynomial.C b) ^ 2 -
        (Polynomial.X - Polynomial.C x₁) * (Polynomial.X - Polynomial.C x₁) *
          (Polynomial.X - Polynomial.C x₃) = 0 := by
      rw [hq_deg, hA0, hB0]
      simp
    exact sub_eq_zero.mp hz
  · have hs_eq : s = (y₁ - y₂) / (x₁ - x₂) :=
      WeierstrassCurve.Affine.slope_of_X_ne (W := affK m) hx
    have hy2_eq : s * x₂ + b = y₂ := by
      have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
      simp only [b, hs_eq]
      field_simp [hne]
      ring
    have hq2 : A * x₂ + B = 0 := by
      have h := hq_eval x₂
      rw [hy2_eq, ← hF2] at h
      simpa using h.symm
    have hA0 : A = 0 := by
      have hdiff : A * (x₁ - x₂) = 0 := by linear_combination hq1 - hq2
      exact (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hx)
    have hB0 : B = 0 := by rw [hA0, zero_mul, zero_add] at hq1; exact hq1
    refine ⟨?_, hy1_eq, hy2_eq, hny3⟩
    have hz : cubicPoly m - (Polynomial.C s * Polynomial.X + Polynomial.C b) ^ 2 -
        (Polynomial.X - Polynomial.C x₁) * (Polynomial.X - Polynomial.C x₂) *
          (Polynomial.X - Polynomial.C x₃) = 0 := by
      rw [hq_deg, hA0, hB0]
      simp
    exact sub_eq_zero.mp hz

/-- Elementary group-law step: for any two points `P, Q ∈ E_m(K)`, there exist
`f ∈ K(E_m)ˣ` and `c ∈ K` with `δ(f) = c + poleTerm P + poleTerm Q - poleTerm (P + Q)`. -/
theorem step_logDeriv [CharZero K] {m : K} (P Q : (affK m).Point) :
    ∃ (f : FunField m) (c : K), f ≠ 0 ∧
      FunField.logDeriv f = FunField.ofK c + poleTerm P + poleTerm Q - poleTerm (P + Q) := by
  have h0 : (FunField.ofK (0 : K) : FunField m) = 0 := by
    apply FunField.ext <;> simp [FunField.ofK, rf_zero]
  cases P with
  | zero =>
    refine ⟨1, 0, one_ne_zero, ?_⟩
    rw [show (WeierstrassCurve.Affine.Point.zero : (affK m).Point) = 0 from rfl, zero_add,
      show poleTerm (0 : (affK m).Point) = 0 from rfl, h0, FunField.logDeriv_one]
    ring
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero =>
      refine ⟨1, 0, one_ne_zero, ?_⟩
      rw [show (WeierstrassCurve.Affine.Point.zero : (affK m).Point) = 0 from rfl, add_zero,
        show poleTerm (0 : (affK m).Point) = 0 from rfl, h0, FunField.logDeriv_one]
      ring
    | some x₂ y₂ h₂ =>
      by_cases hxy : x₁ = x₂ ∧ y₁ = (affK m).negY x₂ y₂
      · obtain ⟨rfl, hy12⟩ := hxy
        have hadd : (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
            WeierstrassCurve.Affine.Point.some x₁ y₂ h₂) = 0 :=
          WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hy12
        refine ⟨FunField.X - FunField.ofK x₁, 0, X_sub_ofK_ne_zero x₁, ?_⟩
        rw [hadd, show poleTerm (0 : (affK m).Point) = 0 from rfl, sub_zero, h0, zero_add]
        have hy2 : y₂ = -y₁ := by
          rw [affK_negY] at hy12
          linear_combination hy12
        simp only [poleTerm, hy2]
        exact logDeriv_vertical (m := m) x₁ y₁
      · set s := (affK m).slope x₁ x₂ y₁ y₂
        set x₃ := (affK m).addX x₁ x₂ s
        set y₃ := (affK m).negAddY x₁ x₂ y₁ s
        set b := y₁ - s * x₁
        obtain ⟨hfac, hy1, hy2, hy3⟩ := chord_tangent_factor h₁.left h₂.left hxy
        have hadd := WeierstrassCurve.Affine.Point.add_some (W := affK m) (h₁ := h₁) (h₂ := h₂) hxy
        have haddY : (affK m).addY x₁ x₂ y₁ s = -y₃ := by
          simp [WeierstrassCurve.Affine.addY, affK, curveK, y₃]
        have hL := logDeriv_line_of_factor (m := m) hfac
        rw [hy1, hy2, hy3] at hL
        have hV := logDeriv_vertical (m := m) x₃ (-y₃)
        rw [neg_neg] at hV
        refine ⟨lineElem s b / (FunField.X - FunField.ofK x₃), s,
          div_ne_zero (lineElem_ne_zero s b) (X_sub_ofK_ne_zero x₃), ?_⟩
        rw [FunField.logDeriv_div (lineElem_ne_zero s b) (X_sub_ofK_ne_zero x₃), hL, hV]
        have hpt : poleTerm (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
            WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) = poleAt x₃ (-y₃) := by
          rw [hadd]
          simp only [poleTerm, s, x₃, haddY]
        rw [hpt]
        simp only [poleTerm]
        ring

/-- Inversion step: for any `P ∈ E_m(K)`, there exist `f ≠ 0` and `c ∈ K` with
`δ(f) = c - poleTerm P - poleTerm (-P)`. -/
theorem neg_logDeriv [CharZero K] {m : K} (P : (affK m).Point) :
    ∃ (f : FunField m) (c : K), f ≠ 0 ∧
      FunField.logDeriv f = FunField.ofK c - poleTerm P - poleTerm (-P) := by
  obtain ⟨f, c, hf, heq⟩ := step_logDeriv P (-P)
  rw [add_neg_cancel, show poleTerm (0 : (affK m).Point) = 0 from rfl, sub_zero] at heq
  refine ⟨f⁻¹, -c, inv_ne_zero hf, ?_⟩
  rw [FunField.logDeriv_inv hf, heq]
  have hneg : (FunField.ofK (-c) : FunField m) = -FunField.ofK c := by
    apply FunField.ext <;> simp [FunField.ofK, map_neg]
  rw [hneg]
  ring

/-- Natural-number multiple step: for `n : ℕ` and `P ∈ E_m(K)`, there exist `f ≠ 0` and `c ∈ K`
with `δ(f) = c + n · poleTerm P - poleTerm (n • P)`. -/
theorem nsmul_logDeriv [CharZero K] {m : K} (n : ℕ) (P : (affK m).Point) :
    ∃ (f : FunField m) (c : K), f ≠ 0 ∧
      FunField.logDeriv f = FunField.ofK c + (n : FunField m) * poleTerm P - poleTerm (n • P) := by
  induction n with
  | zero =>
    refine ⟨1, 0, one_ne_zero, ?_⟩
    have h0 : (FunField.ofK (0 : K) : FunField m) = 0 := by
      apply FunField.ext <;> simp [FunField.ofK, rf_zero]
    simp [FunField.logDeriv_one, h0, poleTerm]
  | succ k ih =>
    obtain ⟨f₁, c₁, hf₁, h₁⟩ := ih
    obtain ⟨f₂, c₂, hf₂, h₂⟩ := step_logDeriv (k • P) P
    refine ⟨f₁ * f₂, c₁ + c₂, mul_ne_zero hf₁ hf₂, ?_⟩
    rw [FunField.logDeriv_mul hf₁ hf₂, h₁, h₂, succ_nsmul, Nat.cast_succ]
    have hc : (FunField.ofK (c₁ + c₂) : FunField m) = FunField.ofK c₁ + FunField.ofK c₂ := by
      apply FunField.ext <;> simp [FunField.ofK, map_add]
    rw [hc]
    ring

/-- Integer multiple step: for `z : ℤ` and `P ∈ E_m(K)`, there exist `f ≠ 0` and `c ∈ K`
with `δ(f) = c + z · poleTerm P - poleTerm (z • P)`. -/
theorem zsmul_logDeriv [CharZero K] {m : K} (z : ℤ) (P : (affK m).Point) :
    ∃ (f : FunField m) (c : K), f ≠ 0 ∧
      FunField.logDeriv f = FunField.ofK c + (z : FunField m) * poleTerm P - poleTerm (z • P) := by
  cases z with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, natCast_zsmul, Int.cast_natCast] using nsmul_logDeriv n P
  | negSucc n =>
    obtain ⟨f₁, c₁, hf₁, h₁⟩ := nsmul_logDeriv (n + 1) P
    obtain ⟨f₂, c₂, hf₂, h₂⟩ := neg_logDeriv ((n + 1) • P)
    refine ⟨f₁⁻¹ * f₂, -c₁ + c₂, mul_ne_zero (inv_ne_zero hf₁) hf₂, ?_⟩
    rw [FunField.logDeriv_mul (inv_ne_zero hf₁) hf₂, FunField.logDeriv_inv hf₁, h₁, h₂]
    have hneg_smul : Int.negSucc n • P = -((n + 1) • P) := negSucc_zsmul P n
    rw [hneg_smul]
    have hc : (FunField.ofK (-c₁ + c₂) : FunField m) = -FunField.ofK c₁ + FunField.ofK c₂ := by
      apply FunField.ext <;> simp [FunField.ofK, map_add, map_neg]
    rw [hc, Int.cast_negSucc, Nat.cast_succ]
    ring

/-- Finite sum step: for any finite family `(z_i, P_i)` on `E_m(K)`, there exist `f ≠ 0` and `c ∈ K`
with `δ(f) = c + ∑ z_i · poleTerm P_i - poleTerm (∑ z_i • P_i)`. -/
theorem sum_logDeriv [CharZero K] {m : K} {α : Type*} (s : Finset α) (z : α → ℤ)
    (P : α → (affK m).Point) :
    ∃ (f : FunField m) (c : K), f ≠ 0 ∧
      FunField.logDeriv f =
        FunField.ofK c + (∑ a ∈ s, (z a : FunField m) * poleTerm (P a)) -
          poleTerm (∑ a ∈ s, z a • P a) := by
  induction s using Finset.induction with
  | empty =>
    refine ⟨1, 0, one_ne_zero, ?_⟩
    have h0 : (FunField.ofK (0 : K) : FunField m) = 0 := by
      apply FunField.ext <;> simp [FunField.ofK, rf_zero]
    simp [FunField.logDeriv_one, h0, poleTerm]
  | insert a t ha ih =>
    obtain ⟨f₁, c₁, hf₁, h₁⟩ := ih
    obtain ⟨f₂, c₂, hf₂, h₂⟩ := zsmul_logDeriv (z a) (P a)
    obtain ⟨f₃, c₃, hf₃, h₃⟩ := step_logDeriv (z a • P a) (∑ b ∈ t, z b • P b)
    refine ⟨f₁ * f₂ * f₃, c₁ + c₂ + c₃, mul_ne_zero (mul_ne_zero hf₁ hf₂) hf₃, ?_⟩
    rw [FunField.logDeriv_mul (mul_ne_zero hf₁ hf₂) hf₃, FunField.logDeriv_mul hf₁ hf₂,
      h₁, h₂, h₃, Finset.sum_insert ha, Finset.sum_insert ha]
    have hc : (FunField.ofK (c₁ + c₂ + c₃) : FunField m) =
        FunField.ofK c₁ + FunField.ofK c₂ + FunField.ofK c₃ := by
      apply FunField.ext <;> simp [FunField.ofK, map_add]
    rw [hc]
    ring

/-- The difference `poleTerm P - poleTerm (-P)` is purely rational: `2 y / (X - x)`. -/
theorem poleTerm_sub_neg {m x y : K} (h : (affK m).Nonsingular x y) :
    poleTerm (WeierstrassCurve.Affine.Point.some x y h) -
      poleTerm (-WeierstrassCurve.Affine.Point.some x y h) =
      FunField.ofRF (rf (Polynomial.C (2 * y)) / rf (Polynomial.X - Polynomial.C x)) := by
  have hneg_ns : (affK m).Nonsingular x (-y) := by
    have h1 := (WeierstrassCurve.Affine.nonsingular_neg (W' := affK m) x y).mpr h
    rwa [affK_negY] at h1
  have hneg : -WeierstrassCurve.Affine.Point.some x y h =
      WeierstrassCurve.Affine.Point.some x (-y) hneg_ns := by
    rw [WeierstrassCurve.Affine.Point.neg_some]
    simp only [affK_negY]
  rw [hneg]
  simp only [poleTerm, poleAt, ← sub_div]
  have hnum : (FunField.Y + FunField.ofK y : FunField m) - (FunField.Y + FunField.ofK (-y)) =
      FunField.ofRF (rf (Polynomial.C (2 * y))) := by
    apply FunField.ext
    · change (0 + rf (Polynomial.C y)) - (0 + rf (Polynomial.C (-y))) = rf (Polynomial.C (2 * y))
      simp only [zero_add, map_neg, map_mul, map_ofNat]
      ring
    · simp [FunField.Y, FunField.ofK, FunField.ofRF]
  have hden : (FunField.X - FunField.ofK x : FunField m) =
      FunField.ofRF (rf (Polynomial.X - Polynomial.C x)) := by
    apply FunField.ext
    · exact (map_sub (algebraMap K[X] (RatFunc K)) Polynomial.X (Polynomial.C x)).symm
    · simp [FunField.X, FunField.ofK, FunField.ofRF]
  rw [hnum, hden]
  change FunField.ofRFHom (rf (Polynomial.C (2 * y))) /
      FunField.ofRFHom (rf (Polynomial.X - Polynomial.C x)) =
    FunField.ofRFHom (rf (Polynomial.C (2 * y)) / rf (Polynomial.X - Polynomial.C x))
  rw [← map_div₀]

/-- Anti-symmetric divisor construction: if `2 • (∑ z_i • P_i) = 0` in `E_m(K)`, then there exist
`g ∈ K(E_m)ˣ`, `λ ∈ K`, and `c₀ ∈ Kˣ` such that `g * g.conj = c₀` and
`δ(g) = λ + ∑ z_i · (poleTerm P_i - poleTerm (-P_i))`. -/
theorem antisymmetric_divisor_exists [CharZero K] {m : K} {α : Type*} (s : Finset α)
    (z : α → ℤ) (P : α → (affK m).Point)
    (hrel : (2 : ℕ) • (∑ a ∈ s, z a • P a) = 0) :
    ∃ (g : FunField m) (lam c₀ : K), g ≠ 0 ∧ c₀ ≠ 0 ∧
      g * g.conj = FunField.ofK c₀ ∧
      FunField.logDeriv g =
        FunField.ofK lam + ∑ a ∈ s, (z a : FunField m) * (poleTerm (P a) - poleTerm (-P a)) := by
  let Q := ∑ a ∈ s, z a • P a
  obtain ⟨f₁, c₁, hf₁, h₁⟩ := sum_logDeriv s z P
  obtain ⟨f₂, c₂, hf₂, h₂⟩ := sum_logDeriv s (fun a => -z a) (fun a => -P a)
  obtain ⟨f₃, c₃, hf₃, h₃⟩ := step_logDeriv Q Q
  have hQ2 : Q + Q = 0 := by simpa [two_nsmul] using hrel
  have hsum2 : ∑ a ∈ s, (-z a) • (-P a) = Q := by
    simp only [neg_smul_neg, Q]
  rw [hsum2] at h₂
  rw [hQ2, show poleTerm (0 : (affK m).Point) = 0 from rfl, sub_zero] at h₃
  set g := f₁ * f₂ * f₃
  have hg : g ≠ 0 := mul_ne_zero (mul_ne_zero hf₁ hf₂) hf₃
  set lam := c₁ + c₂ + c₃
  have hlog : FunField.logDeriv g =
      FunField.ofK lam + ∑ a ∈ s, (z a : FunField m) * (poleTerm (P a) - poleTerm (-P a)) := by
    rw [FunField.logDeriv_mul (mul_ne_zero hf₁ hf₂) hf₃, FunField.logDeriv_mul hf₁ hf₂,
      h₁, h₂, h₃]
    have hc : (FunField.ofK lam : FunField m) =
        FunField.ofK c₁ + FunField.ofK c₂ + FunField.ofK c₃ := by
      apply FunField.ext <;> simp [lam, FunField.ofK, map_add]
    rw [hc]
    have hsum_eq : (∑ a ∈ s, (z a : FunField m) * poleTerm (P a)) +
        (∑ a ∈ s, ((-z a : ℤ) : FunField m) * poleTerm (-P a)) =
        ∑ a ∈ s, (z a : FunField m) * (poleTerm (P a) - poleTerm (-P a)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Int.cast_neg]
      ring
    linear_combination hsum_eq
  have him_zero : (FunField.logDeriv g).im = 0 := by
    rw [hlog, FunField.add_im]
    have hlam0 : (FunField.ofK lam : FunField m).im = 0 := rfl
    rw [hlam0, zero_add]
    have hterm : ∀ a : α, ((z a : FunField m) * (poleTerm (P a) - poleTerm (-P a))).im = 0 := by
      intro a
      cases hPa : P a with
      | zero =>
        rw [show (WeierstrassCurve.Affine.Point.zero : (affK m).Point) = 0 from rfl, neg_zero]
        simp [poleTerm]
      | some x y hxy =>
        rw [poleTerm_sub_neg hxy]
        have hz_eq : (z a : FunField m) = FunField.ofK (z a : K) := by
          have := map_intCast (FunField.ofKHom (m := m)) (z a)
          exact this.symm
        rw [hz_eq]
        simp [FunField.ofK, FunField.ofRF]
    have hsum_im : ∀ t : Finset α,
        (∑ a ∈ t, (z a : FunField m) * (poleTerm (P a) - poleTerm (-P a))).im = 0 := by
      intro t
      induction t using Finset.induction with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, FunField.add_im, hterm a, zero_add, ih]
    exact hsum_im s
  obtain ⟨c₀, hc₀, hnorm⟩ := FunField.mul_conj_const_of_logDeriv_im_zero hg him_zero
  exact ⟨g, lam, c₀, hg, hc₀, hnorm, hlog⟩

/-- Coprime polynomial representation `(u + v Y) / w` of any element `g ∈ K(E_m)ˣ` with constant
norm `g * g.conj = c₀`, together with nonvanishing of `w` at simple roots `0` and `m`. -/
theorem coprime_representation {m c₀ : K} (hm0 : m ≠ 0) (hm1 : m ≠ 1) {g : FunField m}
    (hnorm : g * g.conj = FunField.ofK c₀) :
    ∃ u v w : K[X], w ≠ 0 ∧
      g.re = rf u / rf w ∧ g.im = rf v / rf w ∧
      (∀ p : K[X], p ∣ u → p ∣ v → p ∣ w → IsUnit p) ∧
      u ^ 2 - v ^ 2 * cubicPoly m = Polynomial.C c₀ * w ^ 2 ∧
      w.eval 0 ≠ 0 ∧ w.eval m ≠ 0 ∧
      u.eval 0 ^ 2 = c₀ * w.eval 0 ^ 2 ∧
      u.eval m ^ 2 = c₀ * w.eval m ^ 2 := by
  set p₁ := g.re.num
  set q₁ := g.re.denom
  set p₂ := g.im.num
  set q₂ := g.im.denom
  have hq₁ : q₁ ≠ 0 := RatFunc.denom_ne_zero g.re
  have hq₂ : q₂ ≠ 0 := RatFunc.denom_ne_zero g.im
  set w₀ := q₁ * q₂
  set u₀ := p₁ * q₂
  set v₀ := p₂ * q₁
  have hw₀ : w₀ ≠ 0 := mul_ne_zero hq₁ hq₂
  set d := EuclideanDomain.gcd (EuclideanDomain.gcd u₀ v₀) w₀
  have hd_dvd_w : d ∣ w₀ := EuclideanDomain.gcd_dvd_right _ _
  have hd_dvd_uv : d ∣ EuclideanDomain.gcd u₀ v₀ := EuclideanDomain.gcd_dvd_left _ _
  have hd_dvd_u : d ∣ u₀ := hd_dvd_uv.trans (EuclideanDomain.gcd_dvd_left _ _)
  have hd_dvd_v : d ∣ v₀ := hd_dvd_uv.trans (EuclideanDomain.gcd_dvd_right _ _)
  have hd0 : d ≠ 0 := fun h0 => hw₀ (zero_dvd_iff.mp (h0 ▸ hd_dvd_w))
  obtain ⟨u, hu⟩ := hd_dvd_u
  obtain ⟨v, hv⟩ := hd_dvd_v
  obtain ⟨w, hw⟩ := hd_dvd_w
  have hw_ne : w ≠ 0 := fun h0 => hw₀ (by rw [hw, h0, mul_zero])
  have hre : g.re = rf u / rf w := by
    have h1 : g.re = rf p₁ / rf q₁ := (RatFunc.num_div_denom g.re).symm
    have hq₁0 : rf q₁ ≠ 0 := rf_ne_zero hq₁
    have hq₂0 : rf q₂ ≠ 0 := rf_ne_zero hq₂
    have hw0' : rf w ≠ 0 := rf_ne_zero hw_ne
    have hd0' : rf d ≠ 0 := rf_ne_zero hd0
    rw [h1, div_eq_div_iff hq₁0 hw0']
    apply mul_left_cancel₀ (mul_ne_zero hq₂0 hd0')
    have hu' : rf p₁ * rf q₂ = rf d * rf u := by
      rw [← rf_mul, ← rf_mul]
      exact congrArg rf hu
    have hw' : rf q₁ * rf q₂ = rf d * rf w := by
      rw [← rf_mul, ← rf_mul]
      exact congrArg rf hw
    linear_combination (rf d * rf w) * hu' - (rf d * rf u) * hw'
  have him : g.im = rf v / rf w := by
    have h1 : g.im = rf p₂ / rf q₂ := (RatFunc.num_div_denom g.im).symm
    have hq₁0 : rf q₁ ≠ 0 := rf_ne_zero hq₁
    have hq₂0 : rf q₂ ≠ 0 := rf_ne_zero hq₂
    have hw0' : rf w ≠ 0 := rf_ne_zero hw_ne
    have hd0' : rf d ≠ 0 := rf_ne_zero hd0
    rw [h1, div_eq_div_iff hq₂0 hw0']
    apply mul_left_cancel₀ (mul_ne_zero hq₁0 hd0')
    have hv' : rf p₂ * rf q₁ = rf d * rf v := by
      rw [← rf_mul, ← rf_mul]
      exact congrArg rf hv
    have hw' : rf q₁ * rf q₂ = rf d * rf w := by
      rw [← rf_mul, ← rf_mul]
      exact congrArg rf hw
    linear_combination (rf d * rf w) * hv' - (rf d * rf v) * hw'
  have hcop : ∀ p : K[X], p ∣ u → p ∣ v → p ∣ w → IsUnit p := by
    intro p hpu hpv hpw
    have hdp_u : d * p ∣ u₀ := by rw [hu]; exact mul_dvd_mul_left d hpu
    have hdp_v : d * p ∣ v₀ := by rw [hv]; exact mul_dvd_mul_left d hpv
    have hdp_w : d * p ∣ w₀ := by rw [hw]; exact mul_dvd_mul_left d hpw
    have hdp_d : d * p ∣ d :=
      EuclideanDomain.dvd_gcd (EuclideanDomain.dvd_gcd hdp_u hdp_v) hdp_w
    obtain ⟨k, hk⟩ := hdp_d
    have hpk : p * k = 1 := mul_left_cancel₀ hd0 (by linear_combination -hk)
    exact isUnit_iff_exists_inv.mpr ⟨k, hpk⟩
  have hnorm_poly : u ^ 2 - v ^ 2 * cubicPoly m = Polynomial.C c₀ * w ^ 2 := by
    have hre_n : g.norm = rf (Polynomial.C c₀) :=
      congrArg FunField.re (g.mul_conj.symm.trans hnorm)
    unfold FunField.norm at hre_n
    rw [hre, him] at hre_n
    apply IsFractionRing.injective K[X] (RatFunc K)
    have hw0' : rf w ≠ 0 := rf_ne_zero hw_ne
    simp only [map_sub, map_mul, map_pow]
    rw [div_pow, div_pow, div_mul_eq_mul_div, ← sub_div, div_eq_iff (pow_ne_zero 2 hw0')] at hre_n
    exact hre_n
  have hbranch : ∀ (r : K) (q : K[X]), cubicPoly m = (Polynomial.X - Polynomial.C r) * q →
      q.eval r ≠ 0 → w.eval r ≠ 0 := by
    intro r q hfac hr_simple hwr
    have hlin : Prime (Polynomial.X - Polynomial.C r) := Polynomial.prime_X_sub_C r
    have hdw : (Polynomial.X - Polynomial.C r) ∣ w := Polynomial.dvd_iff_isRoot.mpr hwr
    have hdu2 : (Polynomial.X - Polynomial.C r) ∣ u ^ 2 := by
      have hu2_eq : u ^ 2 = Polynomial.C c₀ * w ^ 2 + v ^ 2 * cubicPoly m := by
        linear_combination hnorm_poly
      rw [hu2_eq, hfac]
      exact dvd_add (dvd_mul_of_dvd_right (dvd_pow hdw (by decide)) _)
        (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
    have hdu : (Polynomial.X - Polynomial.C r) ∣ u := hlin.dvd_of_dvd_pow hdu2
    obtain ⟨u', hu'⟩ := hdu
    obtain ⟨w', hw'⟩ := hdw
    have hrem : (Polynomial.X - Polynomial.C r) ∣ v ^ 2 * q := by
      have h1 : (Polynomial.X - Polynomial.C r) * (v ^ 2 * q) =
          (Polynomial.X - Polynomial.C r) *
            ((Polynomial.X - Polynomial.C r) * (u' ^ 2 - Polynomial.C c₀ * w' ^ 2)) := by
        have := hnorm_poly
        rw [hu', hw', hfac] at this
        linear_combination -this
      have h2 := mul_left_cancel₀ (X_sub_C_ne_zero r) h1
      exact ⟨u' ^ 2 - Polynomial.C c₀ * w' ^ 2, h2⟩
    have hdv2 : (Polynomial.X - Polynomial.C r) ∣ v ^ 2 := by
      rcases hlin.dvd_or_dvd hrem with h | h
      · exact h
      · exfalso
        exact hr_simple (Polynomial.dvd_iff_isRoot.mp h)
    have hdv : (Polynomial.X - Polynomial.C r) ∣ v := hlin.dvd_of_dvd_pow hdv2
    have hunit : IsUnit (Polynomial.X - Polynomial.C r) := hcop _ ⟨u', hu'⟩ hdv ⟨w', hw'⟩
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    rw [natDegree_X_sub_C] at hdeg0
    omega
  have hw0_eval : w.eval 0 ≠ 0 := by
    apply hbranch 0 ((Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C m))
    · simp [cubicPoly]; ring
    · simp [hm0]
  have hwm_eval : w.eval m ≠ 0 := by
    apply hbranch m (Polynomial.X * (Polynomial.X - Polynomial.C 1))
    · simp [cubicPoly]; ring
    · simp [hm0, sub_ne_zero.mpr hm1]
  have hu0_sq : u.eval 0 ^ 2 = c₀ * w.eval 0 ^ 2 := by
    have h := congrArg (Polynomial.eval 0) hnorm_poly
    simp [cubicPoly_eval] at h
    exact h
  have hum_sq : u.eval m ^ 2 = c₀ * w.eval m ^ 2 := by
    have h := congrArg (Polynomial.eval m) hnorm_poly
    simp [cubicPoly_eval] at h
    exact h
  exact ⟨u, v, w, hw_ne, hre, him, hcop, hnorm_poly, hw0_eval, hwm_eval, hu0_sq, hum_sq⟩

end PrincipalAlgebra

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
