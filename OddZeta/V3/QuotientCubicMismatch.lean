module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientCubicCompare
public import OddZeta.V3.QuotientCubicLimit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientCubicMismatch · v3.0.0

The squared projections cannot obey both boundary ratios.
The argument also covers y = 0 and odd total interior dimension.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction.Cubic

open Polynomial Finset

open Filter

open Minor Topology

/-- Incompatible real cross-products force both complex variables to vanish. -/
theorem inconsistent {a b c d : ℝ} {u v : ℂ} (hn : u + v ≠ 0)
    (hlt : a*d < b*c) (he : (a:ℂ)*u^2 = (b:ℂ)*v^2)
    (hf : (c:ℂ)*u^2 = (d:ℂ)*v^2) : False := by
  have hdet : (a:ℂ)*d - b*c ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hlt.ne)
  have hu : u^2 = 0 := by
    apply mul_left_cancel₀ hdet
    linear_combination (d:ℂ)*he - (b:ℂ)*hf
  have hv : v^2 = 0 := by
    apply mul_left_cancel₀ hdet
    linear_combination (c:ℂ)*he - (a:ℂ)*hf
  exact hn (by rw [sq_eq_zero_iff.mp hu,sq_eq_zero_iff.mp hv,add_zero])

/-- If the two exponents have the same parity, the error ratio
increases strictly with the shift. -/
theorem increasing {y z : ℝ} (hy : 0 ≤ y) (hz : 0 < z) :
    y*(y+2)*((y+z+1)*(y+z+3)) < (y+1)*(y+3)*((y+z)*(y+z+2)) := by
  have hp : 0 < z*(2*y^2+6*y+2*y*z+3*z+6) := by positivity
  linear_combination hp

/-- If the two exponents have opposite parity, each larger factor
lies on the same side of the resulting strict inequality. -/
theorem exchange {y z : ℝ} (hy : 0 ≤ y) (hz : 0 < z) :
    y*(y+2)*((y+z)*(y+z+2)) < (y+1)*(y+3)*((y+z+1)*(y+z+3)) := by
  have he : y*(y+2) < (y+1)*(y+3) := by nlinarith
  have hf : (y+z)*(y+z+2) < (y+z+1)*(y+z+3) := by nlinarith
  exact (mul_lt_mul_of_pos_right he (by positivity : 0 < (y+z)*(y+z+2))).trans
    (mul_lt_mul_of_pos_left hf (by positivity))

/-- The two extreme determinants cannot vanish simultaneously. -/
theorem mismatch (D : Data) {y : ℝ} (hy : 0 ≤ y) {k : ℕ} (hk : 0 < k)
    (he : (system D 0 y 1 0).det = 0)
    (hf : (system D k y 1 0).det = 0) : False := by
  have ha := even_error (by decide : 0%2 = 0) y he
  simp only [Nat.cast_zero,add_zero] at ha
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  by_cases hp : k%2 = 0
  · apply inconsistent D.nz (increasing hy hk')
    · push_cast
      exact ha
    push_cast
    exact even_error hp y hf
  apply inconsistent D.nz (exchange hy hk')
  · push_cast
    exact ha
  push_cast
  exact odd_error hp y hf


end OddZeta.V3.Quotient.Obstruction.Cubic

#lint+ docBlameThm
