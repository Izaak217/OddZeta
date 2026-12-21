module

import Batteries.Tactic.Lint
public import OddZeta.V3.IncompleteBetaCompactRank
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Section 7.4 explicit Fermat periods, rotation characters, and symmetries · v3.0.8

Internal proofs of the explicit analytic and algebraic calculations in
Sections 7.4 and 7.6:
1. Rotation character nonvanishing `(1 - ξ^a) * (1 - ξ^b) * B(a/q, b/q) / q ≠ 0`
   and pairwise distinctness of `(ξ^a, ξ^b)` on `ℐ_q` (size `(q-1)(q-2)`).
2. Complementary symmetry `B_t(a, b) + B_{1-t}(b, a) = B(a, b)` for `0 < a, b`
   and `0 < t < 1`.
3. Concrete Section 7.4 identity
   `B_{1/2}(1/3, 1/3) = (1/2) B(1/3, 1/3) = √3 Γ(1/3)^3 / (4π)`.
4. Concrete Section 7.6 complementary counterexample at `q = 3`:
   `B_{7/18}(a/3, b/3) + B_{11/18}(b/3, a/3) = B(a/3, b/3)`.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.FermatExplicit

open Real Complex Set MeasureTheory IncompleteBeta IncompleteBetaRank
open scoped Classical

section RotationCharacters

/-- The primitive `q`-th root of unity `ξ_q = exp(2πi / q)`. -/
def xi (q : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))

/-- `xi q` is a primitive `q`-th root of unity for `q ≥ 1`. -/
theorem xi_isPrimitiveRoot {q : ℕ} (hq : q ≠ 0) : IsPrimitiveRoot (xi q) q := by
  simpa [xi] using Complex.isPrimitiveRoot_exp q hq

/-- For `1 ≤ a < q`, `xi q ^ a ≠ 1`. -/
theorem xi_pow_ne_one {q a : ℕ} (ha1 : 1 ≤ a) (haq : a < q) : xi q ^ a ≠ 1 := by
  have hq : q ≠ 0 := by omega
  intro h
  have hdvd : q ∣ a := (xi_isPrimitiveRoot hq).dvd_of_pow_eq_one a h
  exact Nat.not_dvd_of_pos_of_lt (by omega) haq hdvd

/-- On the compact index set `ℐ_q`, the character pair `(a, b) ↦ (ξ_q^a, ξ_q^b)`
is injective: the `(q - 1)(q - 2)` compact Fermat differentials lie in pairwise
distinct joint eigenspaces of the two rotations `(ρ_x, ρ_y)`. -/
theorem rotation_char_injective {q : ℕ} (hq : 3 ≤ q) :
    Function.Injective (fun p : FermatIndex q => (xi q ^ p.val.1.val, xi q ^ p.val.2.val)) := by
  have hq0 : q ≠ 0 := by omega
  have hprim := xi_isPrimitiveRoot hq0
  intro p₁ p₂ h
  have h1 : xi q ^ p₁.val.1.val = xi q ^ p₂.val.1.val := (Prod.mk.inj h).1
  have h2 : xi q ^ p₁.val.2.val = xi q ^ p₂.val.2.val := (Prod.mk.inj h).2
  have ha : p₁.val.1.val = p₂.val.1.val :=
    hprim.pow_inj p₁.val.1.isLt p₂.val.1.isLt h1
  have hb : p₁.val.2.val = p₂.val.2.val :=
    hprim.pow_inj p₁.val.2.isLt p₂.val.2.isLt h2
  exact Subtype.ext (Prod.ext (Fin.ext ha) (Fin.ext hb))

/-- The complete real Beta function `B(x, y) = Γ(x) Γ(y) / Γ(x + y)` is
strictly positive for `x > 0, y > 0`. -/
theorem beta_gamma_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < Real.Gamma x * Real.Gamma y / Real.Gamma (x + y) :=
  div_pos (mul_pos (Real.Gamma_pos_of_pos hx) (Real.Gamma_pos_of_pos hy))
    (Real.Gamma_pos_of_pos (add_pos hx hy))

/-- Section 7.4 nonvanishing: for every `(a, b) ∈ ℐ_q` (`q ≥ 3`), the rotation
period `(1 - ξ_q^a)(1 - ξ_q^b) B(a/q, b/q) / q` is nonzero. -/
theorem rotation_period_ne_zero {q : ℕ} (hq : 3 ≤ q) (p : FermatIndex q) :
    (1 - xi q ^ p.val.1.val) * (1 - xi q ^ p.val.2.val) *
      (((Real.Gamma ((p.val.1.val : ℝ) / q) * Real.Gamma ((p.val.2.val : ℝ) / q) /
          Real.Gamma ((p.val.1.val : ℝ) / q + (p.val.2.val : ℝ) / q) : ℝ) : ℂ) / (q : ℂ)) ≠ 0 := by
  have h1 : 1 - xi q ^ p.val.1.val ≠ 0 :=
    sub_ne_zero.mpr (xi_pow_ne_one p.property.1 p.val.1.isLt).symm
  have h2 : 1 - xi q ^ p.val.2.val ≠ 0 :=
    sub_ne_zero.mpr (xi_pow_ne_one p.property.2.1 p.val.2.isLt).symm
  have ha : 0 < (p.val.1.val : ℝ) / (q : ℝ) := by
    have : 0 < p.val.1.val := by have := p.property.1; omega
    have : 0 < q := by omega
    positivity
  have hb : 0 < (p.val.2.val : ℝ) / (q : ℝ) := by
    have : 0 < p.val.2.val := by have := p.property.2.1; omega
    have : 0 < q := by omega
    positivity
  have hB : ((Real.Gamma ((p.val.1.val : ℝ) / q) * Real.Gamma ((p.val.2.val : ℝ) / q) /
      Real.Gamma ((p.val.1.val : ℝ) / q + (p.val.2.val : ℝ) / q) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (beta_gamma_pos ha hb).ne'
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_ne_zero (mul_ne_zero h1 h2) (div_ne_zero hB hqC)

end RotationCharacters

section ComplementarySymmetry

/-- The complete real Beta integral `∫_0^1 u^{a-1} (1 - u)^{b-1} du` equals
`Γ(a) Γ(b) / Γ(a + b)` for `a > 0, b > 0`. -/
theorem complete_beta_integral_eq_gamma {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ u in (0 : ℝ)..1, Beta.Euler.betaDensity a b u =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have hEq := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (a : ℂ)) (t := (b : ℂ))
    (by simpa using ha) (by simpa using hb)
  have hGamma : Complex.Gamma ((a : ℂ) + (b : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal]
    exact_mod_cast (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  have hbeta : Complex.betaIntegral (a : ℂ) (b : ℂ) =
      Complex.Gamma (a : ℂ) * Complex.Gamma (b : ℂ) / Complex.Gamma ((a : ℂ) + (b : ℂ)) := by
    rw [eq_div_iff hGamma, mul_comm, hEq]
  have hint : Complex.betaIntegral (a : ℂ) (b : ℂ) =
      ((∫ u in (0 : ℝ)..1, Beta.Euler.betaDensity a b u : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal,
      intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have hu0 : 0 < u := hu.1
    by_cases hu1 : u = 1
    · subst hu1
      simp only [sub_self, Beta.Euler.betaDensity]
      by_cases hb1 : b - 1 = 0
      · have hbc : ((b : ℂ) - 1) = 0 := by exact_mod_cast hb1
        simp [hb1, hbc]
      · have hbc : ((b : ℂ) - 1) ≠ 0 := by exact_mod_cast hb1
        rw [Complex.ofReal_mul, Complex.ofReal_one, sub_self,
          Complex.zero_cpow hbc, Real.zero_rpow hb1, mul_zero,
          Complex.ofReal_zero, mul_zero]
    · have h1u : 0 < 1 - u := sub_pos.mpr (lt_of_le_of_ne hu.2 hu1)
      simp only [Beta.Euler.betaDensity, Complex.ofReal_mul,
        Complex.ofReal_cpow hu0.le, Complex.ofReal_cpow h1u.le,
        Complex.ofReal_sub, Complex.ofReal_one]
  rw [hint, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_div] at hbeta
  exact Complex.ofReal_injective hbeta

/-- Integrability of `betaDensity a b` on the upper tail `[t, 1]` for `t ∈ (0, 1)`
and `b > 0`. -/
theorem integrable_upper {a b t : ℝ} (hb : 0 < b) (ht : t ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable (Beta.Euler.betaDensity a b) volume t 1 := by
  have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  have hlow := IncompleteBeta.integrable hb ht' a
  have hcomp := hlow.comp_sub_left 1
  simp only [sub_zero, sub_sub_cancel] at hcomp
  refine hcomp.symm.congr_ae ?_
  filter_upwards with u
  simp only [Beta.Euler.betaDensity, sub_sub_cancel]
  ring

/-- **Complementary symmetry**: for `a > 0, b > 0` and `t ∈ (0, 1)`,
`B_t(a, b) + B_{1-t}(b, a) = B(a, b) = Γ(a) Γ(b) / Γ(a + b)`. -/
theorem beta_add_complement {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Ioo (0 : ℝ) 1) :
    IncompleteBeta.value a b t + IncompleteBeta.value b a (1 - t) =
      Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have hswap : IncompleteBeta.value b a (1 - t) =
      ∫ u in t..1, Beta.Euler.betaDensity a b u := by
    unfold IncompleteBeta.value Beta.Euler.beta
    have hcomp := intervalIntegral.integral_comp_sub_left
      (f := Beta.Euler.betaDensity b a) (a := t) (b := 1) (1 : ℝ)
    simp only [sub_self] at hcomp
    rw [← hcomp]
    apply intervalIntegral.integral_congr
    intro u _
    simp only [Beta.Euler.betaDensity, sub_sub_cancel]
    ring
  rw [hswap]
  unfold IncompleteBeta.value Beta.Euler.beta
  rw [intervalIntegral.integral_add_adjacent_intervals
    (IncompleteBeta.integrable ha ht b) (integrable_upper hb ht)]
  exact complete_beta_integral_eq_gamma ha hb

/-- **Section 7.6 complementary counterexample (`q = 3`)**: for `t₁ = 7/18` and
`t₂ = 11/18`, every pair `(a, b)` satisfies
`B_{7/18}(a/3, b/3) + B_{11/18}(b/3, a/3) = B(a/3, b/3)`. -/
theorem counterexample_7_18_11_18 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    IncompleteBeta.value ((a : ℝ) / 3) ((b : ℝ) / 3) (7 / 18) +
      IncompleteBeta.value ((b : ℝ) / 3) ((a : ℝ) / 3) (11 / 18) =
      Real.Gamma ((a : ℝ) / 3) * Real.Gamma ((b : ℝ) / 3) /
        Real.Gamma ((a : ℝ) / 3 + (b : ℝ) / 3) := by
  have h11 : (11 / 18 : ℝ) = 1 - 7 / 18 := by norm_num
  rw [h11]
  exact beta_add_complement (by positivity) (by positivity) ⟨by norm_num, by norm_num⟩

/-- **Section 7.4 explicit reflection formula**:
`B_{1/2}(1/3, 1/3) = (1/2) B(1/3, 1/3) = √3 Γ(1/3)^3 / (4π)`. -/
theorem value_half_third_third :
    IncompleteBeta.value (1 / 3) (1 / 3) (1 / 2) =
      √3 * Real.Gamma (1 / 3) ^ 3 / (4 * Real.pi) := by
  have hsym := beta_add_complement (a := (1 / 3 : ℝ)) (b := (1 / 3 : ℝ)) (t := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
  have h12 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  have h23 : (1 / 3 + 1 / 3 : ℝ) = 2 / 3 := by norm_num
  rw [h12, h23] at hsym
  have hrefl : Real.Gamma (1 / 3) * Real.Gamma (2 / 3) = 2 * Real.pi / √3 := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
    have h13 : (1 - 1 / 3 : ℝ) = 2 / 3 := by norm_num
    have hsin : Real.sin (Real.pi * (1 / 3)) = √3 / 2 := by
      rw [mul_one_div]
      exact Real.sin_pi_div_three
    rw [h13, hsin] at h
    rw [h]
    field_simp
  have hG13 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG23 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsq3 : √3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hG23_eq : Real.Gamma (2 / 3) = 2 * Real.pi / (√3 * Real.Gamma (1 / 3)) := by
    apply eq_div_of_mul_eq (mul_ne_zero hsq3 hG13)
    calc Real.Gamma (2 / 3) * (√3 * Real.Gamma (1 / 3))
        = √3 * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) := by ring
      _ = √3 * (2 * Real.pi / √3) := by rw [hrefl]
      _ = 2 * Real.pi := by field_simp
  rw [hG23_eq] at hsym
  have hval : 2 * IncompleteBeta.value (1 / 3) (1 / 3) (1 / 2) =
      √3 * Real.Gamma (1 / 3) ^ 3 / (2 * Real.pi) := by
    calc 2 * IncompleteBeta.value (1 / 3) (1 / 3) (1 / 2)
        = IncompleteBeta.value (1 / 3) (1 / 3) (1 / 2) +
            IncompleteBeta.value (1 / 3) (1 / 3) (1 / 2) := by ring
      _ = Real.Gamma (1 / 3) * Real.Gamma (1 / 3) /
            (2 * Real.pi / (√3 * Real.Gamma (1 / 3))) := hsym
      _ = √3 * Real.Gamma (1 / 3) ^ 3 / (2 * Real.pi) := by field_simp
  calc IncompleteBeta.value (1 / 3) (1 / 3) (1 / 2)
      = (2 * IncompleteBeta.value (1 / 3) (1 / 3) (1 / 2)) / 2 := by ring
    _ = (√3 * Real.Gamma (1 / 3) ^ 3 / (2 * Real.pi)) / 2 := by rw [hval]
    _ = √3 * Real.Gamma (1 / 3) ^ 3 / (4 * Real.pi) := by ring

end ComplementarySymmetry

end OddZeta.V3.FermatExplicit

end

#lint+ docBlameThm
