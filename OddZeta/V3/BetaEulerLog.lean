module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerPath
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerLog · v3.0.0

The elementary pole parts have a common primitive after reversal.
This fixes the principal logarithmic constant exactly.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Euler

open Real Set MeasureTheory Filter Topology

variable {q : ℕ} {s t x y : ℝ} {ε z w : ℂ}


/-- The logarithm on the negative of a nonidentity rotation is unambiguous. -/
theorem neg_slit (k : Slot q) : -root k ∈ Complex.slitPlane := by
  simpa using slit (x := 0) k zero_le_one (by norm_num)

/-- Ordinary primitive of the elementary pole part, with its branch
chosen on the full real segment. -/
theorem basic_deriv (k : Slot q) (hx : 0 ≤ x) (ht : 0 < t) :
    HasDerivAt (fun a : ℝ => Complex.log ((a:ℂ)-root k*t)) (basic k t x) x := by
  have h := ((hasDerivAt_id' x).ofReal_comp.sub_const (root k*t)).clog_real
    (slit k ht.le (add_pos_of_nonneg_of_pos hx ht))
  simpa only [Complex.ofReal_one,basic] using! h

/-- The same derivative with a rotated argument. This choice avoids
any unproved addition rule for principal complex logarithms. -/
theorem inverse_deriv (k : Slot q) (hx : 0 ≤ x) (ht : 0 < t) :
    HasDerivAt (fun a : ℝ => Complex.log ((t:ℂ)-root (opposite k)*a)) (basic k t x) x := by
  have h := ((hasDerivAt_const x (t:ℂ)).sub
    ((hasDerivAt_id' x).ofReal_comp.const_mul (root (opposite k)))).clog_real
    (slit (opposite k) hx (add_pos_of_pos_of_nonneg ht hx))
  have h₁ := no_pole k hx ht
  have h₂ := Complex.slitPlane_ne_zero (slit (opposite k) hx (add_pos_of_pos_of_nonneg ht hx))
  rw [root_opposite] at h₂
  convert h using 1
  simp only [Pi.sub_apply,Complex.ofReal_one,root_opposite,basic]
  have hr := root_ne_zero k
  rw [div_eq_div_iff h₁ h₂]
  field_simp
  ring

/-- The elementary part of the antisymmetrization, with the required
principal constant. -/
theorem basic_difference (k : Slot q) (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    (∫ x in 0..s, basic k t x) - (∫ x in 0..t, basic (opposite k) s x) =
      (Real.log s:ℂ) - Real.log t - Complex.log (-root k) := by
  have h₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => Complex.log ((t:ℂ)-root (opposite k)*x))
    (fun _ hx => inverse_deriv k (interior hs hx).1 ht.1) (basic_integrable k hs ht.1)
  have h₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => Complex.log ((x:ℂ)-root (opposite k)*s))
    (fun _ hx => basic_deriv (opposite k) (interior ht hx).1 hs.1)
    (basic_integrable (opposite k) ht hs.1)
  rw [h₁,h₂,Complex.ofReal_zero,mul_zero,sub_zero,zero_sub,← neg_mul,
    Complex.log_mul_ofReal s hs.1 _ (neg_ne_zero.mpr (root_ne_zero _)),
    Complex.ofReal_log ht.1.le,root_opposite,← inv_neg,
    Complex.log_inv _ (Complex.slitPlane_arg_ne_pi (neg_slit k))]
  ring


end OddZeta.V3.Beta.Euler

#lint+ docBlameThm
