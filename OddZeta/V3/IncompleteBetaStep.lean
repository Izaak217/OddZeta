module

import Batteries.Tactic.Lint
public import OddZeta.V3.IncompleteBetaAffine
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rational incomplete beta recurrence and terminal slots · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.IncompleteBeta

open Real Set MeasureTheory Beta.Euler
open scoped Classical


variable {a b : ℚ} {t : ℝ}

/-- The numerical complex coordinate of an incomplete beta integral
with rational parameters and a real upper endpoint. -/
def entry (a b : ℚ) (t : ℝ) : ℂ := (value (a : ℝ) (b : ℝ) t : ℂ)

/-- The first shift has exact rational coefficient a/(a+b). -/
theorem step_left (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : (t : ℂ) ∈ algebraicClosure ℚ ℂ) :
    Affine (entry (a+1) b t) (entry a b t) := by
  let A := algebraicClosure ℚ ℂ
  refine ⟨a/(a+b),div_ne_zero ha.ne' (add_pos ha hb).ne',
    -(boundary (a:ℝ) (b:ℝ) t : ℂ) / ((a+b : ℚ) : ℂ),
    A.div_mem (A.neg_mem (boundary_mem ht ht' a b)) (SubfieldClass.ratCast_mem A _),?_⟩
  rw [entry,entry,Rat.cast_add,Rat.cast_one,raise_left (by exact_mod_cast ha)
    (by exact_mod_cast hb) ht]
  push_cast
  ring

/-- The second shift has exact rational coefficient b/(a+b). -/
theorem step_right (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : (t : ℂ) ∈ algebraicClosure ℚ ℂ) :
    Affine (entry a (b+1) t) (entry a b t) := by
  let A := algebraicClosure ℚ ℂ
  refine ⟨b/(a+b),div_ne_zero hb.ne' (add_pos ha hb).ne',
    (boundary (a:ℝ) (b:ℝ) t : ℂ) / ((a+b : ℚ) : ℂ),
    A.div_mem (boundary_mem ht ht' a b) (SubfieldClass.ratCast_mem A _),?_⟩
  rw [entry,entry,Rat.cast_add,Rat.cast_one,raise_right (by exact_mod_cast ha)
    (by exact_mod_cast hb) ht]
  push_cast
  ring

/-- One in the second slot leaves an algebraic value. -/
theorem terminal_right (ha : 0 < a) (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : (t : ℂ) ∈ algebraicClosure ℚ ℂ) :
    entry a 1 t ∈ algebraicClosure ℚ ℂ := by
  rw [entry,Rat.cast_one,right_one (by exact_mod_cast ha),Complex.ofReal_div,
    Complex.ofReal_ratCast]
  exact (algebraicClosure ℚ ℂ).div_mem (rpow_mem ht.1.le ht' a)
    (SubfieldClass.ratCast_mem _ _)

/-- One in the first slot leaves an algebraic value. -/
theorem terminal_left (hb : 0 < b) (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : (t : ℂ) ∈ algebraicClosure ℚ ℂ) :
    entry 1 b t ∈ algebraicClosure ℚ ℂ := by
  rw [entry,Rat.cast_one,left_one (by exact_mod_cast hb),Complex.ofReal_div,
    Complex.ofReal_ratCast,Complex.ofReal_sub,Complex.ofReal_one]
  let A := algebraicClosure ℚ ℂ
  refine A.div_mem (A.sub_mem A.one_mem (rpow_mem (sub_nonneg.mpr ht.2.le) ?_ b))
    (SubfieldClass.ratCast_mem _ _)
  rw [Complex.ofReal_sub,Complex.ofReal_one]
  exact A.sub_mem A.one_mem ht'

end OddZeta.V3.IncompleteBeta
end

#lint+ docBlameThm
