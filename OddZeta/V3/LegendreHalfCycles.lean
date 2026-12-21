module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreCorrection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreHalfCycles · v3.0.0

The two actual half-periods on the complementary segment and
their orientation on the sheet with negative imaginary ordinate.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms

open Real Set MeasureTheory

variable {m s t a b x : ℝ}


/-- Generic substitution on the second interval, parameterized by
the complement m of the original parameter. -/
theorem substitute_Z {f g : ℝ → ℝ} (hm : m ∈ Ioo (0:ℝ) 1)
    (he : ∀ a ∈ Ioo (0:ℝ) (π/2), Z' m a * f (Z m a) = g a) (hg : Continuous g) :
    IntervalIntegrable f volume 1 (1-m)⁻¹ ∧
      (∫ x in 1..(1-m)⁻¹, f x) = ∫ a in 0..π/2, g a := by
  have h := substitute (u := Z m) (u' := Z' m) (f := f) (g := g)
    (by positivity : (0:ℝ) ≤ π/2) (Z_deriv hm)
    (fun _ hx => (Z'_pos hm hx).le) (fun _ hx => he _ hx) hg
  rwa [(Z_endpoints m).1,(Z_endpoints m).2] at h

/-- The complementary parameter is also admissible. -/
theorem complement (hm : m ∈ Ioo (0:ℝ) 1) : 1-m ∈ Ioo (0:ℝ) 1 :=
  ⟨sub_pos.mpr hm.2,sub_lt_self 1 hm.1⟩

/-- Real part after extracting the factor i on the second segment. -/
theorem second_segment_first (hm : m ∈ Ioo (0:ℝ) 1) :
    IntervalIntegrable (complementaryFirst m) volume 1 m⁻¹ ∧
      (∫ x in 1..m⁻¹, complementaryFirst m x) = K (1-m) := by
  have h := substitute_Z (complement hm)
    (fun _ ha => pull_complementary_first (complement hm) ha) (inv_D_cont (complement hm))
  rwa [sub_sub_cancel,← K_eq (complement hm)] at h

/-- Real factor of the second-kind integral along the same segment. -/
theorem second_segment_second (hm : m ∈ Ioo (0:ℝ) 1) :
    IntervalIntegrable (complementarySecond m) volume 1 m⁻¹ ∧
      (∫ x in 1..m⁻¹, complementarySecond m x) = K (1-m) - E (1-m) := by
  have h := substitute_Z (complement hm)
    (fun _ ha => pull_complementary_second (complement hm) ha)
    (correction_cont (complement hm))
  rwa [sub_sub_cancel,correction_integral (complement hm)] at h

/-- The prescribed negative imaginary sheet on the complementary interval. -/
def imaginaryY (m x : ℝ) : ℂ := -Complex.I * (radical m x:ℂ)

/-- It satisfies the complex cubic equation, including both branch points. -/
theorem imaginaryY_sq (hm : m ∈ Ioo (0:ℝ) 1) (hx : x ∈ Icc (1:ℝ) m⁻¹) :
    imaginaryY m x ^ 2 = (poly m x:ℂ) := by
  have h₁ := sub_nonpos.mpr hx.1
  have hx' := zero_le_one.trans hx.1
  have h₂ : 0 ≤ 1-m*x := by
    have h := mul_le_mul_of_nonneg_left hx.2 hm.1.le
    rw [mul_inv_cancel₀ hm.1.ne'] at h
    exact sub_nonneg.mpr h
  have hr : 0 ≤ -poly m x :=
    neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hx' h₁) h₂)
  rw [imaginaryY,mul_pow,neg_sq,Complex.I_sq,← Complex.ofReal_pow,
    radical,sq_sqrt hr,Complex.ofReal_neg,neg_mul_neg,one_mul]

/-- The first complex differential has the expected orientation. -/
theorem imaginary_first (m x : ℝ) :
    1 / (2*imaginaryY m x) = Complex.I * (complementaryFirst m x:ℂ) := by
  rw [imaginaryY,complementaryFirst]
  push_cast
  simp only [one_div,mul_inv,inv_neg,Complex.inv_I,neg_neg]
  ring

/-- Integrals of the actual complex differential coefficients on the
second segment, with the Tate orientation used for the comparison matrix. -/
theorem second_half (hm : m ∈ Ioo (0:ℝ) 1) :
    (∫ x in 1..m⁻¹, 1 / (2*imaginaryY m x)) = Complex.I * (K (1-m):ℂ) ∧
      (∫ x in 1..m⁻¹, (1-(m:ℂ)*x) * (1 / (2*imaginaryY m x))) =
        Complex.I * ((K (1-m):ℂ) - E (1-m)) := by
  constructor
  · simp_rw [imaginary_first]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,
      (second_segment_first hm).2]
  have he (x : ℝ) : (1-(m:ℂ)*x) * (1 / (2*imaginaryY m x)) =
      Complex.I * (complementarySecond m x:ℂ) := by
    rw [imaginary_first,complementarySecond]
    push_cast
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,
    (second_segment_second hm).2,Complex.ofReal_sub]


end OddZeta.V3.Legendre.Forms

#lint+ docBlameThm
