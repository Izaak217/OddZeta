module

import Batteries.Tactic.Lint
public import OddZeta.V3.IncompleteBetaFourier
public import OddZeta.V3.IncompleteBetaComplement
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact rational function and its principal logarithm primitive · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.IncompleteBeta

open Real Set MeasureTheory Beta.Euler
open scoped Classical


open Finset Beta

variable {q m : ℕ} {x : ℝ}

/-- The odd rotations at level 2q give all poles of the elementary
integrand, each with residue minus the m-th power of that root. -/
theorem partial_fractions (hq : 0 < q) (hm : 0 < m) (hmq : m ≤ q) (hx : 0 ≤ x) :
    ∑ k ∈ oddRotations (2*q), -(root k^m) * basic k 1 x =
      (elementary q m x : ℂ) := by
  have hp : 1 + (x : ℂ)^q ≠ 0 := by
    rw [← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  rw [elementary,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one,
    Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,Complex.ofReal_pow,
    ← weighted_geo hq hm hmq,Finset.sum_div]
  refine sum_congr rfl fun k hk ↦ ?_
  have hh : (x : ℂ) - root k ≠ 0 := by simpa using no_pole k hx one_pos
  have he := geo_eq q (root k) x
  rw [root_odd rfl k hk,sub_neg_eq_add,add_comm] at he
  rw [basic,Complex.ofReal_one,mul_one,← mul_div_assoc,mul_one,
    div_eq_div_iff hh hp,← he]
  ring

/-- Both terms in the endpoint difference use the principal branch on
the same segment. No logarithm of a quotient is substituted. -/
def logPrimitive (q m : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ oddRotations (2*q), -(root k^m) * Complex.log ((x:ℂ)-root k)

/-- The principal primitive differentiates correctly on the whole
nonnegative real ray, including past one. -/
theorem logPrimitive_deriv (hq : 0 < q) (hm : 0 < m) (hmq : m ≤ q) (hx : 0 ≤ x) :
    HasDerivAt (logPrimitive q m) (elementary q m x : ℂ) x := by
  rw [← partial_fractions hq hm hmq hx]
  unfold logPrimitive
  apply HasDerivAt.fun_sum
  intro k _
  simpa only [Complex.ofReal_one,mul_one] using!
    (basic_deriv k hx one_pos).const_mul (-(root k^m))

end OddZeta.V3.IncompleteBeta
end

#lint+ docBlameThm
