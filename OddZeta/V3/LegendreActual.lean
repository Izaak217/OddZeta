module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreSquare
public import OddZeta.V3.LegendreResidues
public import OddZeta.V3.LegendreInfinity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreActual · v3.0.0

The chart calculations apply to the actual normalized comparison
differential, its real path and both of its genuine poles.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms

open Real Set MeasureTheory

variable {m s t a b x : ℝ}


/-- On the real path the pullback of the complex coefficient is the
normalized real integrand, pointwise with the integral convention at endpoints. -/
theorem coeff_real (m t x : ℝ) :
    Chart.coeff m t (y m t) x (y m x) = (xi m t x:ℂ) := by
  unfold Chart.coeff xi third omega
  push_cast
  rfl

/-- The complex coefficient has the required path integral without
dropping any branch endpoint. -/
theorem coeff_integral (hm : m ∈ Ioo (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    (∫ x in 0..s, Chart.coeff m t (y m t) x (y m x)) =
      2*(A m t:ℂ)*P m s t := by
  simp_rw [coeff_real]
  rw [intervalIntegral.integral_ofReal]
  change (normalized m s t:ℂ) = _
  rw [(normalized_eq hm hs ⟨ht.1.le,ht.2.le⟩).2]
  push_cast
  rfl

/-- Both poles lie strictly beyond the second finite branch point. -/
theorem pole_above (hm : m ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    m⁻¹ < (m*t)⁻¹ := by
  rw [← one_div,← one_div]
  exact one_div_lt_one_div_of_lt (mul_pos hm.1 ht.1) (by nlinarith [hm.1,ht.2])

/-- The analytic ordinate lies on the same complex cubic. -/
theorem complex_square (hm : m ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    (y m t:ℂ)^2 = Chart.cubic m t := by
  rw [← Complex.ofReal_pow,y_sq hm ht,poly,Chart.cubic]
  push_cast
  rfl

/-- The actual poles at the translate and its negative have the
ordered residues +1 and −1 in the local abscissa coordinate. -/
theorem actual_residues (hm : m ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    let v := (y m t:ℂ)
    let w := Chart.branch (Chart.cubic m)
    let b := Chart.poleY m t v
    Chart.Simple (fun z => Chart.coeff m t v z (w b z)) (Chart.poleX m t) 1 ∧
    Chart.Simple (fun z => Chart.coeff m t v z (w (-b) z)) (Chart.poleX m t) (-1) :=
  Chart.residues (Complex.ofReal_ne_zero.mpr hm.1.ne') (Complex.ofReal_ne_zero.mpr ht.1.ne')
    (Complex.ofReal_ne_zero.mpr (y_pos hm ht).ne') (complex_square hm ht)

/-- On the affine curve, the only points where the extra denominator
vanishes are exactly the two stated points. -/
theorem only_poles (hm : m ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1)
    {z u : ℂ} (hu : u^2 = Chart.cubic m z) :
    1-(m:ℂ)*t*z = 0 ↔ z = Chart.poleX m t ∧
      (u = Chart.poleY m t (y m t) ∨ u = -Chart.poleY m t (y m t)) := by
  have h₁ := Complex.ofReal_ne_zero.mpr hm.1.ne'
  have h₂ := Complex.ofReal_ne_zero.mpr ht.1.ne'
  constructor
  · intro hz
    have he : z = Chart.poleX m t := by
      by_contra hn
      exact Chart.denom_ne_zero h₁ h₂ hn hz
    rw [he,Chart.pole_sq h₁ h₂ (complex_square hm ht)] at hu
    exact ⟨he,sq_eq_sq_iff_eq_or_eq_neg.mp hu⟩
  rintro ⟨rfl,_⟩
  rw [Chart.poleX,mul_inv_cancel₀ (mul_ne_zero h₁ h₂),sub_self]


end OddZeta.V3.Legendre.Forms

#lint+ docBlameThm
