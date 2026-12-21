module

import Batteries.Tactic.Lint
public import OddZeta.V3.IncompleteBetaFermat
public import OddZeta.V3.LegendreForms
public import OddZeta.V3.IncompleteBetaCompactRank
public import OddZeta.V3.FermatTwoPrimeCriterion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Section 7.7: CM elliptic examples, formula (7.10), Chowla–Selberg (7.11), and real CM rank · v3.0.8

Internal formalization of all four pieces of Section 7.7:
1. Formula (7.10) for the `m = 1/2` Legendre curve:
   for `t ∈ (0, 1)`, `z = t^{1/4}`, `s = 2 z^2 / (1 + z^2)`, `Y = √(1 - z^4)`,
   - `F_{1/2}(s) = (√2 / 4) B_t(1/4, 1/2)`,
   - `2 G_{1/2}(s) - F_{1/2}(s) = √2 (z Y / (1 + z^2) + (1/4) B_t(3/4, 1/2))`.
2. Concrete endpoint verification at `t = 11 / 14` (`q = 4, ℓ = 11, r = 3`):
   `11.Prime`, `11 > 2 * 4`, `3.Prime`, `¬ 3 ∣ 4`, `v_{11}(11/14) = 1`, `v_3(3/14) = 1`.
3. From the Chowla–Selberg product formula (7.11) (external theorem `[Gross, §3]`)
   and the Legendre/cup-product relation `Ω * η₂ ∈ AlgNumbers^\times * (2πi)`,
   deduce both `Ω ∈ D_3` and `η₂ ∈ D_3`.
4. Real-endpoint CM rank lemma: for an imaginary quadratic field `K = ℚ(θ)`
   (`θ ≠ conj θ`) acting on a `K`-vector space with a conjugate-linear involution
   fixing a real family `v : I → V`, `ℚ`-linear independence implies `K`-linear
   independence (`dim_K = dim_ℚ = r`).
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.EllipticCM

open Real Set MeasureTheory IncompleteBeta Legendre.Forms Legendre.LogBridge
open scoped Classical

section Formula710

/-- The rational substitution `φ(z) = 2 z^2 / (1 + z^2)` in Section 7.7. -/
def phi (z : ℝ) : ℝ := 2 * z ^ 2 / (1 + z ^ 2)

/-- Derivative `φ'(z) = 4 z / (1 + z^2)^2`. -/
def phi' (z : ℝ) : ℝ := 4 * z / (1 + z ^ 2) ^ 2

/-- `φ(0) = 0`. -/
theorem phi_zero : phi 0 = 0 := by simp [phi]

/-- Derivative of `φ` at every real `z`. -/
theorem phi_hasDerivAt (z : ℝ) : HasDerivAt phi (phi' z) z := by
  unfold phi phi'
  have hden : 1 + z ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (4 * z) z := by
    convert ((hasDerivAt_id' z).pow 2).const_mul 2 using 1
    ring
  have h2 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * z) z := by
    convert (hasDerivAt_const z (1 : ℝ)).add ((hasDerivAt_id' z).pow 2) using 1
    ring
  convert h1.div h2 hden using 1
  field_simp
  ring

/-- `φ` is continuous on `ℝ`. -/
theorem phi_continuous : Continuous phi := by
  unfold phi
  exact (continuous_const.mul (continuous_id.pow 2)).div
    (continuous_const.add (continuous_id.pow 2)) fun x => by positivity

/-- For `z ∈ (0, 1)`, `φ(z) ∈ (0, 1)`. -/
theorem phi_mem_Ioo {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) : phi z ∈ Ioo (0 : ℝ) 1 := by
  have hz0 := hz.1
  have hz1 := hz.2
  have hsq : z ^ 2 < 1 := by nlinarith
  have hden : 0 < 1 + z ^ 2 := by positivity
  refine ⟨by unfold phi; positivity, ?_⟩
  unfold phi
  rw [div_lt_one hden]
  linarith

/-- Key algebraic identity for the Legendre cubic at `m = 1/2` along `x = φ(z)`:
`poly (1/2) (φ(z)) = 2 z^2 (1 - z^4) / (1 + z^2)^4`. -/
theorem poly_half_phi (z : ℝ) :
    poly (1 / 2) (phi z) = 2 * z ^ 2 * (1 - z ^ 4) / (1 + z ^ 2) ^ 4 := by
  have hden : 1 + z ^ 2 ≠ 0 := by positivity
  unfold poly phi
  field_simp
  ring

/-- Exact square root `y (1/2) (φ(z)) = √2 * z * √(1 - z^4) / (1 + z^2)^2` for `z ∈ (0, 1)`. -/
theorem y_half_phi {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    y (1 / 2) (phi z) = √2 * z * √(1 - z ^ 4) / (1 + z ^ 2) ^ 2 := by
  have hz0 := hz.1
  have h1z : 0 < 1 - z ^ 4 := by
    have : z ^ 4 < 1 := pow_lt_one₀ hz0.le hz.2 (by norm_num)
    linarith
  have hden : 0 < (1 + z ^ 2) ^ 2 := by positivity
  unfold y
  rw [poly_half_phi]
  have hpow4 : (1 + z ^ 2) ^ 4 = ((1 + z ^ 2) ^ 2) ^ 2 := by ring
  rw [hpow4, Real.sqrt_div (by positivity), Real.sqrt_sq hden.le,
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hz0.le]

/-- Pullback of the first-kind differential: `φ'(z) * omega (1/2) (φ(z)) = √2 / √(1 - z^4)`. -/
theorem pullback_omega_half {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    phi' z * omega (1 / 2) (phi z) = √2 / √(1 - z ^ 4) := by
  have hz0 : z ≠ 0 := hz.1.ne'
  have h1z : 0 < 1 - z ^ 4 := by
    have : z ^ 4 < 1 := pow_lt_one₀ hz.1.le hz.2 (by norm_num)
    linarith
  have hY : √(1 - z ^ 4) ≠ 0 := (Real.sqrt_pos.mpr h1z).ne'
  have h2 : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hden : 1 + z ^ 2 ≠ 0 := by positivity
  unfold omega phi'
  rw [y_half_phi hz]
  have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp
  nlinarith [hsq2]

/-- Pullback of the second-kind differential:
`φ'(z) * eta (1/2) (φ(z)) = √2 / ((1 + z^2) * √(1 - z^4))`. -/
theorem pullback_eta_half {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    phi' z * eta (1 / 2) (phi z) = √2 / ((1 + z ^ 2) * √(1 - z ^ 4)) := by
  have hden : 1 + z ^ 2 ≠ 0 := by positivity
  have hfac : 1 - (1 / 2 : ℝ) * phi z = 1 / (1 + z ^ 2) := by
    unfold phi
    field_simp
    ring
  unfold eta
  rw [hfac, show phi' z * (1 / (1 + z ^ 2) * omega (1 / 2) (phi z)) =
      1 / (1 + z ^ 2) * (phi' z * omega (1 / 2) (phi z)) by ring,
    pullback_omega_half hz]
  field_simp

/-- Derivative of the algebraic boundary term in eq. (7.10):
`d/dz (z * √(1 - z^4) / (1 + z^2)) = (2 / (1 + z^2) - 1 - z^2) / √(1 - z^4)`. -/
theorem boundary_term_deriv {z : ℝ} (hz : z ∈ Ico (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ => x * √(1 - x ^ 4) / (1 + x ^ 2))
      ((2 / (1 + z ^ 2) - 1 - z ^ 2) / √(1 - z ^ 4)) z := by
  have h1z : 0 < 1 - z ^ 4 := by
    have : z ^ 4 < 1 := pow_lt_one₀ hz.1 hz.2 (by norm_num)
    linarith
  have hY : √(1 - z ^ 4) ≠ 0 := (Real.sqrt_pos.mpr h1z).ne'
  have hden : 1 + z ^ 2 ≠ 0 := by positivity
  have hYsq : √(1 - z ^ 4) ^ 2 = 1 - z ^ 4 := Real.sq_sqrt h1z.le
  have hYderiv : HasDerivAt (fun x : ℝ => √(1 - x ^ 4))
      (-2 * z ^ 3 / √(1 - z ^ 4)) z := by
    have h := ((hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_id' z).pow 4)).sqrt h1z.ne'
    convert h using 1
    dsimp only [Pi.sub_apply, Pi.pow_apply]
    field_simp
    ring
  have hnum : HasDerivAt (fun x : ℝ => x * √(1 - x ^ 4))
      (1 * √(1 - z ^ 4) + z * (-2 * z ^ 3 / √(1 - z ^ 4))) z :=
    (hasDerivAt_id' z).mul hYderiv
  have hden_d : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * z) z := by
    convert (hasDerivAt_const z (1 : ℝ)).add ((hasDerivAt_id' z).pow 2) using 1
    ring
  convert hnum.div hden_d hden using 1
  field_simp
  nlinarith [hYsq]

/-- Helper connecting `fermat 4 1 2 z` to `4 * ∫_0^z (1 / √(1 - x^4)) dx`. -/
theorem fermat_4_1_2 {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    fermat 4 1 2 z = 4 * ∫ x in (0 : ℝ)..z, (1 / √(1 - x ^ 4)) := by
  unfold fermat
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_le hz.1.le]
  intro x hx
  have h1x : 0 < 1 - x ^ 4 := by
    have : x ^ 4 < 1 := pow_lt_one₀ hx.1.le (hx.2.trans hz.2) (by norm_num)
    linarith
  unfold fermatDensity
  have hexp : ((2 : ℕ) : ℝ) / (4 : ℕ) - 1 = -(1 / 2 : ℝ) := by norm_num
  dsimp only
  rw [Nat.sub_self, pow_zero, mul_one, hexp, Real.rpow_neg h1x.le, ← Real.sqrt_eq_rpow]
  norm_num

/-- Helper connecting `fermat 4 3 2 z` to `4 * ∫_0^z (x^2 / √(1 - x^4)) dx`. -/
theorem fermat_4_3_2 {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    fermat 4 3 2 z = 4 * ∫ x in (0 : ℝ)..z, (x ^ 2 / √(1 - x ^ 4)) := by
  unfold fermat
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_uIoo
  rw [uIoo_of_le hz.1.le]
  intro x hx
  have h1x : 0 < 1 - x ^ 4 := by
    have : x ^ 4 < 1 := pow_lt_one₀ hx.1.le (hx.2.trans hz.2) (by norm_num)
    linarith
  unfold fermatDensity
  have hexp : ((2 : ℕ) : ℝ) / (4 : ℕ) - 1 = -(1 / 2 : ℝ) := by norm_num
  dsimp only
  rw [show 3 - 1 = 2 by rfl, hexp, Real.rpow_neg h1x.le, ← Real.sqrt_eq_rpow]
  norm_num
  ring

/-- **Formula (7.10), first identity**: for `t ∈ (0, 1)`, `z = t^{1/4}`, `s = 2 z^2 / (1 + z^2)`,
`F_{1/2}(s) = (√2 / 4) * B_t(1/4, 1/2)`. -/
theorem eq_7_10_F {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    let z := IncompleteBeta.radical 4 t
    F (1 / 2) (phi z) = (√2 / 4) * IncompleteBeta.value (1 / 4) (1 / 2) t := by
  intro z
  have hz : z ∈ Ioo (0 : ℝ) 1 := IncompleteBeta.radical_mem (by norm_num) ht
  have hsub := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (g := omega (1 / 2)) (f := phi) (f' := phi')
    (phi_continuous.continuousOn)
    (fun x _ => phi_hasDerivAt x)
    (fun x hx => by
      rw [min_eq_left hz.1.le, max_eq_right hz.1.le] at hx
      have := hx.1; unfold phi'; positivity)
  rw [phi_zero] at hsub
  have hF : F (1 / 2) (phi z) = ∫ x in (0 : ℝ)..z, (√2 / √(1 - x ^ 4)) := by
    unfold F
    rw [← hsub]
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le hz.1.le]
    intro x hx
    exact pullback_omega_half ⟨hx.1, hx.2.trans hz.2⟩
  have hB := (fermat_substitute (q := 4) (m := 1) (by norm_num) (by norm_num) 2 ht).2
  have h14 : ((1 : ℕ) : ℝ) / (4 : ℕ) = 1 / 4 := by norm_num
  have h24 : ((2 : ℕ) : ℝ) / (4 : ℕ) = 1 / 2 := by norm_num
  rw [h14, h24] at hB
  rw [hF, hB, fermat_4_1_2 hz]
  have hconst : ∫ x in (0 : ℝ)..z, (√2 / √(1 - x ^ 4)) =
      √2 * ∫ x in (0 : ℝ)..z, (1 / √(1 - x ^ 4)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  rw [hconst]
  ring

/-- **Formula (7.10), second identity**: for `t ∈ (0, 1)`, `z = t^{1/4}`, `s = 2 z^2 / (1 + z^2)`,
`Y = √(1 - z^4)`,
`2 G_{1/2}(s) - F_{1/2}(s) = √2 * (z * Y / (1 + z^2) + (1/4) * B_t(3/4, 1/2))`. -/
theorem eq_7_10_G {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    let z := IncompleteBeta.radical 4 t
    2 * G (1 / 2) (phi z) - F (1 / 2) (phi z) =
      √2 * (z * √(1 - z ^ 4) / (1 + z ^ 2) + (1 / 4) * IncompleteBeta.value (3 / 4) (1 / 2) t) := by
  intro z
  have hz : z ∈ Ioo (0 : ℝ) 1 := IncompleteBeta.radical_mem (by norm_num) ht
  have hsubF := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (g := omega (1 / 2)) (f := phi) (f' := phi')
    (phi_continuous.continuousOn)
    (fun x _ => phi_hasDerivAt x)
    (fun x hx => by
      rw [min_eq_left hz.1.le, max_eq_right hz.1.le] at hx
      have := hx.1; unfold phi'; positivity)
  have hsubG := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (g := eta (1 / 2)) (f := phi) (f' := phi')
    (phi_continuous.continuousOn)
    (fun x _ => phi_hasDerivAt x)
    (fun x hx => by
      rw [min_eq_left hz.1.le, max_eq_right hz.1.le] at hx
      have := hx.1; unfold phi'; positivity)
  rw [phi_zero] at hsubF hsubG
  have hF : F (1 / 2) (phi z) = ∫ x in (0 : ℝ)..z, (√2 / √(1 - x ^ 4)) := by
    unfold F
    rw [← hsubF]
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le hz.1.le]
    intro x hx
    exact pullback_omega_half ⟨hx.1, hx.2.trans hz.2⟩
  have hG : G (1 / 2) (phi z) = ∫ x in (0 : ℝ)..z, (√2 / ((1 + x ^ 2) * √(1 - x ^ 4))) := by
    unfold G
    rw [← hsubG]
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le hz.1.le]
    intro x hx
    exact pullback_eta_half ⟨hx.1, hx.2.trans hz.2⟩
  have hcont_Y : ContinuousOn (fun x : ℝ => √(1 - x ^ 4)) (Icc 0 z) :=
    (continuousOn_const.sub (continuousOn_id.pow 4)).sqrt
  have hY_ne : ∀ x ∈ Icc (0 : ℝ) z, √(1 - x ^ 4) ≠ 0 := fun x hx =>
    (Real.sqrt_pos.mpr (by
      have : x ^ 4 < 1 := pow_lt_one₀ hx.1 (hx.2.trans_lt hz.2) (by norm_num)
      linarith)).ne'
  have hint1 : IntervalIntegrable (fun x : ℝ => √2 / ((1 + x ^ 2) * √(1 - x ^ 4))) volume 0 z := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hz.1.le]
    refine continuousOn_const.div
      ((continuousOn_const.add (continuousOn_id.pow 2)).mul hcont_Y) fun x hx => ?_
    exact mul_ne_zero (by positivity) (hY_ne x hx)
  have hint2 : IntervalIntegrable (fun x : ℝ => √2 / √(1 - x ^ 4)) volume 0 z := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hz.1.le]
    exact continuousOn_const.div hcont_Y hY_ne
  have hint_bnd :
      IntervalIntegrable (fun x : ℝ => (2 / (1 + x ^ 2) - 1 - x ^ 2) / √(1 - x ^ 4)) volume 0 z := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hz.1.le]
    refine (((continuousOn_const.div (continuousOn_const.add (continuousOn_id.pow 2))
      fun x _ => (add_pos_of_pos_of_nonneg one_pos (sq_nonneg x)).ne').sub
      continuousOn_const).sub (continuousOn_id.pow 2)).div
      hcont_Y hY_ne
  have hint_sq : IntervalIntegrable (fun x : ℝ => x ^ 2 / √(1 - x ^ 4)) volume 0 z := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hz.1.le]
    exact (continuousOn_id.pow 2).div hcont_Y hY_ne
  have hFTC : ∫ x in (0 : ℝ)..z, ((2 / (1 + x ^ 2) - 1 - x ^ 2) / √(1 - x ^ 4)) =
      z * √(1 - z ^ 4) / (1 + z ^ 2) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => x * √(1 - x ^ 4) / (1 + x ^ 2))
      (f' := fun x : ℝ => (2 / (1 + x ^ 2) - 1 - x ^ 2) / √(1 - x ^ 4))
      (fun x hx => by
        rw [uIcc_of_le hz.1.le] at hx
        exact boundary_term_deriv ⟨hx.1, hx.2.trans_lt hz.2⟩)
      hint_bnd
    simpa using h
  have hB3 := (fermat_substitute (q := 4) (m := 3) (by norm_num) (by norm_num) 2 ht).2
  have h34 : ((3 : ℕ) : ℝ) / (4 : ℕ) = 3 / 4 := by norm_num
  have h24 : ((2 : ℕ) : ℝ) / (4 : ℕ) = 1 / 2 := by norm_num
  rw [h34, h24] at hB3
  rw [hG, hF, hB3, fermat_4_3_2 hz, ← hFTC]
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (hint1.const_mul 2) hint2,
    show (1 / 4 : ℝ) * (4 * ∫ x in (0 : ℝ)..z, x ^ 2 / √(1 - x ^ 4)) =
      ∫ x in (0 : ℝ)..z, x ^ 2 / √(1 - x ^ 4) by ring,
    ← intervalIntegral.integral_add hint_bnd hint_sq,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hz.1.le] at hx
  have hYx : √(1 - x ^ 4) ≠ 0 := hY_ne x hx
  have hdx : 1 + x ^ 2 ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (sq_nonneg x)).ne'
  field_simp
  ring

end Formula710

section ConcreteEndpoint1114

/-- Section 7.7 concrete endpoint check at `q = 4, t = 11/14`:
`ℓ = 11 > 2 * 4`, `r = 3 ∤ 4`, `v_{11}(11/14) = 1`, `v_3(1 - 11/14) = 1`. -/
theorem endpoint_11_14_passes_7_7 :
    Nat.Prime 11 ∧ 2 * 4 < 11 ∧ Nat.Prime 3 ∧ ¬ 3 ∣ 4 ∧
      (11 : ℚ) / 14 ∈ Ioo (0 : ℚ) 1 ∧
      1 - (11 : ℚ) / 14 = 3 / 14 ∧
      (11 ∣ 11 ∧ ¬ 11 ^ 2 ∣ 11 ∧ ¬ 11 ∣ 14) ∧
      (3 ∣ 3 ∧ ¬ 3 ^ 2 ∣ 3 ∧ ¬ 3 ∣ 14) := by
  refine ⟨by decide, by norm_num, by decide, by norm_num,
    ⟨by norm_num, by norm_num⟩, by norm_num,
    ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩⟩

end ConcreteEndpoint1114

section ChowlaSelbergMembership

/-- Helper: `(Real.pi : ℂ) ∈ D3` and every `Complex.Gamma (a / d)` (`0 < a < d`) lies in `D3`. -/
theorem pi_and_gamma_mem_D3 :
    (Real.pi : ℂ) ∈ D3 ∧
      ∀ (a d : ℕ), 0 < a → a < d → Complex.Gamma (((a : ℚ) / d : ℚ) : ℂ) ∈ D3 := by
  have hD0_D3 : D0 ≤ D3 := by
    have h1 : D0 ≤ D1 := fun _ hx => IntermediateField.subset_adjoin ℚ _ (.inl hx)
    have h2 : D1 ≤ D2 := fun _ hx => IntermediateField.subset_adjoin ℚ _ (.inl hx)
    have h2g : D2 ≤ extendBy D2 gammaValue := fun _ hx =>
      IntermediateField.subset_adjoin ℚ _ (.inl hx)
    have h3 : extendBy D2 gammaValue ≤ D3 := fun x hx =>
      mem_algebraicClosure_iff.mpr
        (isAlgebraic_algebraMap (⟨x, hx⟩ : extendBy D2 gammaValue))
    exact (h1.trans h2).trans (h2g.trans h3)
  constructor
  · exact hD0_D3 (Lerch.values_mem_comparison none)
  · intro a d ha had
    have hnonpole : GammaWeight.Nonpole ((a : ℚ) / d) := by
      intro n hn
      have hpos : (0 : ℚ) < (a : ℚ) / d := by
        have : 0 < d := by omega
        positivity
      have hle : (-(n : ℚ)) ≤ 0 := by
        have : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
        linarith
      linarith
    have hmem2g : Complex.Gamma (((a : ℚ) / d : ℚ) : ℂ) ∈ extendBy D2 gammaValue :=
      IntermediateField.subset_adjoin ℚ _ (.inr ⟨⟨(a : ℚ) / d, hnonpole⟩, rfl⟩)
    exact mem_algebraicClosure_iff.mpr
      (isAlgebraic_algebraMap (⟨_, hmem2g⟩ : extendBy D2 gammaValue))

/-- **Section 7.7 Chowla–Selberg membership**:
Given the Chowla–Selberg product relation (7.11) (external theorem `[Gross, §3]`)
and the nondegenerate cup-product relation `Ω * η₂ = β * (2πi)` (`β ∈ AlgNumbers^\times`),
both the first-kind period `Ω` and the second-kind period `η₂` of a CM elliptic curve
belong to `D_3` (which is algebraically closed in `ℂ`). -/
theorem cm_periods_mem_D3 {Ω η₂ : ℂ} (hΩ : Ω ≠ 0)
    {d h w : ℕ} (hh : 0 < h) (ε : ℕ → ℤ)
    {α β : ℂ} (hα : α ∈ AlgNumbers) (hβ : β ∈ AlgNumbers)
    (h711 : Ω ^ (24 * h) =
      α * (2 * (Real.pi : ℂ)) ^ (12 * h) *
        ∏ a ∈ (Finset.Ioo 0 d).filter (fun a => Nat.Coprime a d),
          (Complex.Gamma (((a : ℚ) / d : ℚ) : ℂ)) ^ (6 * (w : ℤ) * ε a))
    (hcup : Ω * η₂ = β * (2 * (Real.pi : ℂ) * Complex.I)) :
    Ω ∈ D3 ∧ η₂ ∈ D3 := by
  have hpi := pi_and_gamma_mem_D3.1
  have hgam := pi_and_gamma_mem_D3.2
  have hAlg : AlgNumbers ≤ D3 := IncompleteBetaRank.algNumbers_le_D3
  have h2_mem : (2 : ℂ) ∈ D3 := by exact_mod_cast D3.natCast_mem 2
  have hpow_mem : Ω ^ (24 * h) ∈ D3 := by
    rw [h711]
    refine D3.mul_mem (D3.mul_mem (hAlg hα) (pow_mem (D3.mul_mem h2_mem hpi) (12 * h))) ?_
    refine D3.prod_mem fun a ha => ?_
    have ha' := Finset.mem_Ioo.mp (Finset.mem_filter.mp ha).1
    exact zpow_mem (hgam a d ha'.1 ha'.2) _
  have hΩ_mem : Ω ∈ D3 := by
    let E := extendBy D2 gammaValue
    have hpow_alg : IsAlgebraic E (Ω ^ (24 * h)) := mem_algebraicClosure_iff.mp hpow_mem
    have hpos : 0 < 24 * h := by omega
    exact mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow hpos hpow_alg)
  have hI_mem : Complex.I ∈ D3 := by
    apply hAlg
    refine mem_algebraicClosure_iff.mpr ⟨Polynomial.X ^ 2 + 1, ?_, by simp⟩
    intro h0
    have h1 := congrArg (Polynomial.eval (0 : ℚ)) h0
    norm_num at h1
  have hη_mem : η₂ ∈ D3 := by
    have heq : η₂ = β * (2 * (Real.pi : ℂ) * Complex.I) / Ω :=
      eq_div_of_mul_eq hΩ (by rw [mul_comm, hcup])
    rw [heq]
    exact D3.div_mem (D3.mul_mem (hAlg hβ)
      (D3.mul_mem (D3.mul_mem h2_mem hpi) hI_mem)) hΩ_mem
  exact ⟨hΩ_mem, hη_mem⟩

end ChowlaSelbergMembership

section RealCMRank

/-- **Section 7.7 real-endpoint CM rank lemma**:
Let `K` be a quadratic extension of `ℚ` generated by `θ` with conjugation `conj`
satisfying `conj θ ≠ θ` and `∀ c : K, ∃ a b : ℚ, c = a + b * θ` (`conj` fixes `ℚ`).
If `V` is a `K`-vector space carrying a conjugate-linear involution `σ : V →+ V`
(`σ (c • x) = conj c • σ x`) that fixes a family `v : I → V`, then `ℚ`-linear
independence of `v` implies `K`-linear independence of `v`. -/
theorem real_cm_linearIndependent
    {K V I : Type} [Field K] [CharZero K] [AddCommGroup V] [Module ℚ V] [Module K V]
    [IsScalarTower ℚ K V]
    (conj : K →+* K) (θ : K) (hθ : conj θ ≠ θ)
    (hbasis : ∀ c : K, ∃ a b : ℚ, c = (a : K) + (b : K) * θ)
    (σ : V →+ V) (hσ_smul : ∀ (c : K) (x : V), σ (c • x) = conj c • σ x)
    (v : I → V) (hreal : ∀ i, σ (v i) = v i)
    (hQ : LinearIndependent ℚ v) :
    LinearIndependent K v := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  choose a b hab using fun j => hbasis (c j)
  have hsum : ∑ j ∈ s, ((a j : K) • v j + (b j : K) • (θ • v j)) = 0 := by
    rw [← hc]
    apply Finset.sum_congr rfl
    intro j _
    rw [hab j, add_smul, mul_smul]
  have hsum' : (∑ j ∈ s, (a j : K) • v j) + θ • (∑ j ∈ s, (b j : K) • v j) = 0 := by
    rw [Finset.sum_add_distrib] at hsum
    rw [← hsum]
    congr 1
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_comm]
  have hconj_sum :
      (∑ j ∈ s, (a j : K) • v j) + conj θ • (∑ j ∈ s, (b j : K) • v j) = 0 := by
    have h0 := congrArg σ hsum'
    rw [map_zero, map_add, map_sum, hσ_smul, map_sum] at h0
    have hfix : ∀ (q : I → ℚ), ∑ j ∈ s, σ ((q j : K) • v j) = ∑ j ∈ s, (q j : K) • v j := by
      intro q
      apply Finset.sum_congr rfl
      intro j _
      rw [hσ_smul, map_ratCast, hreal j]
    rw [hfix a, hfix b] at h0
    exact h0
  have hdiff : (θ - conj θ) • (∑ j ∈ s, (b j : K) • v j) = 0 := by
    rw [sub_smul]
    calc θ • (∑ j ∈ s, (b j : K) • v j) - conj θ • (∑ j ∈ s, (b j : K) • v j)
        = ((∑ j ∈ s, (a j : K) • v j) + θ • (∑ j ∈ s, (b j : K) • v j)) -
          ((∑ j ∈ s, (a j : K) • v j) + conj θ • (∑ j ∈ s, (b j : K) • v j)) := by abel
      _ = 0 - 0 := by rw [hsum', hconj_sum]
      _ = 0 := sub_self 0
  have hb_sum : ∑ j ∈ s, b j • v j = 0 := by
    have hne : θ - conj θ ≠ 0 := sub_ne_zero.mpr hθ.symm
    have h0 := (smul_eq_zero.mp hdiff).resolve_left hne
    simpa only [Rat.cast_smul_eq_qsmul] using h0
  have ha_sum : ∑ j ∈ s, a j • v j = 0 := by
    have hb0 : ∑ j ∈ s, (b j : K) • v j = 0 := by
      simpa only [Rat.cast_smul_eq_qsmul] using hb_sum
    rw [hb0, smul_zero, add_zero] at hsum'
    simpa only [Rat.cast_smul_eq_qsmul] using hsum'
  have hbi : b i = 0 := (linearIndependent_iff'.mp hQ) s b hb_sum i hi
  have hai : a i = 0 := (linearIndependent_iff'.mp hQ) s a ha_sum i hi
  rw [hab i, hai, hbi, Rat.cast_zero, zero_mul, add_zero]

end RealCMRank

end OddZeta.V3.EllipticCM

end

#lint+ docBlameThm
