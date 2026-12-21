module

import Batteries.Tactic.Lint
public import OddZeta.V3.IncompleteBetaSubstitution
public import OddZeta.V3.IncompleteBetaReduction
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unregularized incomplete beta as an actual Fermat integral · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.IncompleteBeta

open Real Set MeasureTheory Beta.Euler
open scoped Classical


variable {q m n : ℕ} {x t : ℝ}

/-- The differential on the positive branch of x^q + y^q = 1. -/
def fermatDensity (q m n : ℕ) (x : ℝ) : ℝ :=
  (q : ℝ) * x^(m-1) * (1-x^q)^((n : ℝ)/q-1)

/-- The compact-path coordinate with the full Jacobian included. -/
def fermat (q m n : ℕ) (s : ℝ) : ℝ := ∫ x in 0..s, fermatDensity q m n x

/-- Exact cancellation of the fractional first power with the derivative
of the power map, away from the lower endpoint. -/
theorem cancel_power (hq : 0 < q) (hm : 0 < m) (hx : 0 < x) :
    ((q : ℝ)*x^(q-1)) * (x^q)^((m : ℝ)/q-1) = (q : ℝ)*x^(m-1) := by
  have hh (k : ℕ) (hk : 0 < k) : x^k = x^(k-1)*x := by
    rw [← pow_succ,Nat.sub_add_cancel hk]
  rw [rpow_sub (pow_pos hx q),rpow_one,← rpow_natCast_mul hx.le,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hq.ne'),rpow_natCast,hh m hm,hh q hq]
  field_simp

/-- The substitution u = x^q evaluates the ordinary incomplete beta
period for every positive numerator m, including all noncompact cases. -/
theorem fermat_substitute (hq : 0 < q) (hm : 0 < m) (n : ℕ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable (fermatDensity q m n) volume 0 (radical q t) ∧
    value ((m : ℝ)/q) ((n : ℝ)/q) t = fermat q m n (radical q t) := by
  let f := fun x : ℝ ↦ x^q
  let f' := fun x : ℝ ↦ (q : ℝ)*x^(q-1)
  refine substitute (f := f) (f' := f') (by positivity) ht (radical_pos _ ht.1)
    (by unfold f; fun_prop) ?_ ?_ (zero_pow hq.ne') (radical_pow hq ht.1.le) ?_
  · intro x _
    simpa [f,f'] using! (hasDerivAt_id' x).pow q
  · intro x hx
    have hx0 := hx.1
    unfold f'
    positivity
  · intro x hx
    dsimp only [f,f',betaDensity,fermatDensity]
    rw [← mul_assoc,cancel_power hq hm hx.1]

/-- Complex-cast form for use in period fields. -/
theorem entry_fermat (hq : 0 < q) (hm : 0 < m) (n : ℕ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    entry ((m : ℚ)/q) ((n : ℚ)/q) t = (fermat q m n (radical q t) : ℂ) := by
  rw [entry,Rat.cast_div,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,Rat.cast_natCast,
    (fermat_substitute hq hm n ht).2]

/-- The Fermat endpoint has algebraic coordinates over an algebraic
upper limit. The chosen abscissa uses the positive real root. -/
theorem radical_algebraic (hq : 0 < q) (ht : 0 ≤ t)
    (ht' : (t : ℂ) ∈ algebraicClosure ℚ ℂ) : (radical q t : ℂ) ∈ algebraicClosure ℚ ℂ := by
  apply mem_algebraicClosure_iff.mpr
  apply IsAlgebraic.of_pow hq
  rw [← Complex.ofReal_pow,radical_pow hq ht]
  exact mem_algebraicClosure_iff.mp ht'

end OddZeta.V3.IncompleteBeta
end

#lint+ docBlameThm
