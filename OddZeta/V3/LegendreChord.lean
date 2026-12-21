module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreTranslate
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreChord · v3.0.0

The analytic addition laws agree with the affine chord formulas
on the locus of unequal input abscissae.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms.Abel

open Real Set MeasureTheory Filter Topology

variable {m s t a b x y u v : ℝ}


/-- The addition and subtraction numerators have an exact product. -/
theorem conjugate_top (hy : y^2 = poly m x) (hb : b^2 = poly m a) :
    topX m a b x y * topX m a (-b) x y = (x-a)^2 * den m a x ^ 2 := by
  unfold topX base den
  ring_nf
  simp only [hy,hb,poly]
  ring

/-- An abscissa translate can vanish only for equal input abscissae. -/
theorem absc_eq_of_add_zero (hm : m ∈ Ioo (0:ℝ) 1) (hz : absc hm (u+v) = 0) :
    absc hm u = absc hm v := by
  have hd := pow_ne_zero 2 (den_pos hm (absc_mem hm v) u).ne'
  rw [(addition hm u v).1,addX,div_eq_zero_iff] at hz
  have he := conjugate_top (ord_sq hm u) (ord_sq hm v)
  rw [hz.resolve_right hd,zero_mul,eq_comm,mul_eq_zero] at he
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (he.resolve_right hd))

/-- The chord slope has the expected abscissa after translation by Q. -/
theorem chord_square (hy : y^2 = poly m x) (hb : b^2 = poly m a) :
    (y-b)^2 + (1+m-m*(x+a))*(x-a)^2 = topX m a (-b) x y := by
  unfold topX base
  ring_nf
  simp only [hy,hb,poly]
  ring

/-- The abscissa given by the chord formula is reciprocal to the real
translated abscissa. -/
theorem chord_X (hy : y^2 = poly m x) (hb : b^2 = poly m a) (hx : x ≠ a)
    (hd : den m a x ≠ 0) :
    ((y-b)/(x-a))^2 + (1+m-m*(x+a)) = (addX m a b x y)⁻¹ := by
  have hxa := sub_ne_zero.mpr hx
  have h := conjugate_top hy hb
  apply eq_inv_of_mul_eq_one_left
  rw [addX,div_pow,div_add' _ _ _ (pow_ne_zero _ hxa),chord_square hy hb]
  rw [div_mul_div_comm,mul_comm,h,div_self (mul_ne_zero (pow_ne_zero _ hxa) (pow_ne_zero _ hd))]

/-- A mixed identity needed for the ordinate calculation. -/
theorem chord_cross (hy : y^2 = poly m x) (hb : b^2 = poly m a) :
    (x*b-a*y)*topX m a b x y = (x-a)*den m a x*(x*b+a*y) := by
  unfold topX base den
  ring_nf
  simp only [hy,hb,poly]
  ring

/-- A second mixed identity for the ordinate. -/
theorem chord_linear (hy : y^2 = poly m x) (hb : b^2 = poly m a) :
    (x-a)*topY m a b x y = den m a x*topX m a b x y*(y-b) +
      m*(x-a)*(x*b+a*y)*topX m a b x y := by
  unfold topY topX base factor poly' den
  ring_nf
  simp only [hy,hb,poly]
  ring

/-- The translated ordinate, before dividing by the abscissa. -/
theorem chord_Y_mul (hy : y^2 = poly m x) (hb : b^2 = poly m a) (hd : den m a x ≠ 0) :
    (x-a)*addY m a b x y = (y-b)*addX m a b x y + m*(x*b-a*y)*addX m a b x y ^ 2 := by
  unfold addX addY
  field_simp
  linear_combination den m a x * chord_linear hy hb - m*topX m a b x y * chord_cross hy hb

/-- The actual ordinate identity for the chord construction. -/
theorem chord_Y (hy : y^2 = poly m x) (hb : b^2 = poly m a) (hx : x ≠ a)
    (hd : den m a x ≠ 0) (hn : addX m a b x y ≠ 0) :
    -((y-b)/(x-a))*((addX m a b x y)⁻¹-m*x)-m*y =
      -addY m a b x y / addX m a b x y ^ 2 := by
  have hxa := sub_ne_zero.mpr hx
  field_simp
  linear_combination chord_Y_mul hy hb hd


end OddZeta.V3.Legendre.Forms.Abel

#lint+ docBlameThm
