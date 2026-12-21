module

import Batteries.Tactic.Lint
public import OddZeta.V3.IncompleteBetaFermat
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The complementary-parameter change of variables · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.IncompleteBeta

open Real Set MeasureTheory Beta.Euler
open scoped Classical


variable {q m n : ℕ} {x t : ℝ}

/-- Changing u/(1-u) to x^q gives the indicated real upper limit. -/
def upper (q : ℕ) (t : ℝ) : ℝ := radical q (t/(1-t))

/-- The rational substitution on the nonnegative ray. -/
def rationalMap (q : ℕ) (x : ℝ) : ℝ := x^q/(1+x^q)

/-- Its real derivative. -/
def jacobian (q : ℕ) (x : ℝ) : ℝ := (q : ℝ)*x^(q-1)/(1+x^q)^2

/-- The elementary rational integrand in the complementary case. -/
def elementary (q m : ℕ) (x : ℝ) : ℝ := (q : ℝ)*x^(m-1)/(1+x^q)

/-- The rational substitution ends at the desired incomplete argument. -/
theorem rational_end (hq : 0 < q) (ht : t ∈ Ioo (0 : ℝ) 1) :
    rationalMap q (upper q t) = t := by
  have hh := sub_pos.mpr ht.2
  have hv := div_pos ht.1 hh
  rw [rationalMap,upper,radical_pow hq hv.le]
  apply (div_eq_iff (add_pos one_pos hv).ne').mpr
  field_simp
  ring

/-- The new real upper limit is strictly positive. -/
theorem upper_pos (q : ℕ) (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < upper q t :=
  radical_pos _ (div_pos ht.1 (sub_pos.mpr ht.2))

/-- The complementary substitution also preserves algebraicity of the
marked endpoint. -/
theorem upper_algebraic (hq : 0 < q) (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : (t : ℂ) ∈ algebraicClosure ℚ ℂ) : (upper q t : ℂ) ∈ algebraicClosure ℚ ℂ := by
  let A := algebraicClosure ℚ ℂ
  apply radical_algebraic hq (div_pos ht.1 (sub_pos.mpr ht.2)).le
  rw [Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one]
  exact A.div_mem ht' (A.sub_mem A.one_mem ht')

/-- Derivative and monotonicity on the nonnegative ray. -/
theorem rational_deriv (q : ℕ) (hx : 0 ≤ x) :
    HasDerivAt (rationalMap q) (jacobian q x) x ∧ 0 ≤ jacobian q x := by
  have hu := (hasDerivAt_id' x).pow q
  have hv := (hasDerivAt_const x (1 : ℝ)).add hu
  have hd := hu.div hv (by dsimp; positivity)
  constructor
  · convert hd using 1
    · rfl
    · simp only [jacobian,Pi.add_apply,Pi.pow_apply]
      ring
  · unfold jacobian
    positivity

end OddZeta.V3.IncompleteBeta
end

#lint+ docBlameThm
