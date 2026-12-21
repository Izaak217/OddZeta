module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDifferentials
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreComplementary · v3.0.0

The change x = 1/(1−m sin² a) on the second segment, with m the
complementary parameter. The real factors of both pullbacks are explicit.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms

open Real Set MeasureTheory

variable {m s t a b x : ℝ}


/-- Coordinate on the second real segment for complementary parameter m. -/
def Z (m a : ℝ) : ℝ := (1-m*X a)⁻¹

/-- Positive derivative in the open first quadrant. -/
def Z' (m a : ℝ) : ℝ := m*X' a / (1-m*X a)^2

/-- Positive square root of minus the original cubic on the second segment. -/
def radical (m x : ℝ) : ℝ := √(-poly m x)

/-- Real factor of the differential of the first kind on the second segment. -/
def complementaryFirst (m x : ℝ) : ℝ := 1 / (2*radical m x)

/-- Real factor of the differential of the second kind on the second segment. -/
def complementarySecond (m x : ℝ) : ℝ := (1-m*x) * complementaryFirst m x

/-- Transformed second integral. -/
def correction (m a : ℝ) : ℝ := m*cos a^2 / D m a^3

/-- Primitive of the difference between the correction and K−E. -/
def boundary (m a : ℝ) : ℝ := m*sin a*cos a / D m a

/-- The complementary change has the displayed derivative. -/
theorem Z_deriv (hm : m ∈ Ioo (0:ℝ) 1) (a : ℝ) :
    HasDerivAt (Z m) (Z' m a) a := by
  have h := ((hasDerivAt_const a (1:ℝ)).sub ((X_deriv a).const_mul m)).inv
    (one_sub_pos hm (X_mem a).2).ne'
  unfold Z Z'
  simpa only [Pi.sub_apply,Pi.inv_apply,zero_sub,neg_neg] using! h

/-- The coordinate runs strictly from 1 to 1/(1−m). -/
theorem Z'_pos (hm : m ∈ Ioo (0:ℝ) 1) (ha : a ∈ Ioo (0:ℝ) (π/2)) :
    0 < Z' m a :=
  div_pos (mul_pos hm.1 (X'_pos ha)) (pow_pos (one_sub_pos hm (X_mem a).2) _)

/-- Values at the two branch points. -/
theorem Z_endpoints (m : ℝ) : Z m 0 = 1 ∧ Z m (π/2) = (1-m)⁻¹ := by
  simp [Z,X]

/-- The complementary substitution removes both square-root singularities. -/
theorem radical_Z (hm : m ∈ Ioo (0:ℝ) 1) (ha : a ∈ Ioo (0:ℝ) (π/2)) :
    radical (1-m) (Z m a) = m*sin a*cos a / D m a^3 := by
  obtain ⟨hs,hc⟩ := sin_cos_pos ha
  have h₀ := hm.1
  have hd := D_pos hm a
  have he : -poly (1-m) (Z m a) = (m*sin a*cos a / D m a^3)^2 := by
    have hd' := one_sub_pos hm (X_mem a).2
    rw [Z,poly,div_pow,show (D m a^3)^2 = (D m a^2)^3 by ring,D_sq hm,
      mul_pow,mul_pow,cos_sq',← X]
    field_simp
    ring
  rw [radical,he,sqrt_sq (by positivity)]

/-- First-kind pullback on the sheet with negative imaginary ordinate. -/
theorem pull_complementary_first (hm : m ∈ Ioo (0:ℝ) 1)
    (ha : a ∈ Ioo (0:ℝ) (π/2)) :
    Z' m a * complementaryFirst (1-m) (Z m a) = (D m a)⁻¹ := by
  obtain ⟨hs,hc⟩ := sin_cos_pos ha
  have h₀ := hm.1
  have hd := D_pos hm a
  rw [complementaryFirst,radical_Z hm ha,Z',X',← D_sq hm]
  field_simp

/-- Second-kind pullback on the same sheet. -/
theorem pull_complementary_second (hm : m ∈ Ioo (0:ℝ) 1)
    (ha : a ∈ Ioo (0:ℝ) (π/2)) :
    Z' m a * complementarySecond (1-m) (Z m a) = correction m a := by
  have hd := D_pos hm a
  rw [complementarySecond,mul_left_comm,pull_complementary_first hm ha,
    Z,← D_sq hm,correction]
  field_simp
  ring_nf
  rw [D_sq hm,cos_sq']
  unfold X
  ring


end OddZeta.V3.Legendre.Forms

#lint+ docBlameThm
