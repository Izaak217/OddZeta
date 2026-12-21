module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixFermat
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Unrestricted positive rational incomplete beta values are curve periods · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.IncompleteBeta

open Real Set MeasureTheory Beta.Euler
open scoped Classical


open Curve

variable {a b : ℚ} {m n q : ℕ} {t : ℝ}

/-- The full rational-parameter column, including the complementary
and integral cases, is a curve period. Here the second numerator may be
zero since the endpoint is strictly less than one. -/
theorem entry_fraction_mem (hm : 0 < m) (n : ℕ) (hq : 0 < q)
    (ht : t ∈ Ioo (0 : ℝ) 1) (ha : (t : ℂ) ∈ AlgNumbers) :
    entry ((m : ℚ)/q) ((n : ℚ)/q) t ∈ curvePeriodField := by
  rw [entry_fermat hq hm n ht]
  exact fermat_mem hq hm n (radical_mem hq ht) (radical_algebraic hq ht.1.le ha)

/-- Curve-period membership of the unregularized incomplete beta integral
at every algebraic interior endpoint and all positive rational arguments. -/
theorem entry_mem (ha : 0 < a) (hb : 0 < b)
    (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : (t : ℂ) ∈ AlgNumbers) :
    entry a b t ∈ curvePeriodField := by
  obtain ⟨m,n,q,hm,_,hq,rfl,rfl⟩ := common ha hb
  exact entry_fraction_mem hm n hq ht ht'

/-- The same result for the parameter-first real interval integral. -/
theorem value_mem (ha : 0 < a) (hb : 0 < b)
    (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : (t : ℂ) ∈ AlgNumbers) :
    (value (a : ℝ) (b : ℝ) t : ℂ) ∈ curvePeriodField :=
  entry_mem ha hb ht ht'

end OddZeta.V3.IncompleteBeta
end

#lint+ docBlameThm
