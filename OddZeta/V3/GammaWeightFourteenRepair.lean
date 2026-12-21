module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightFourteenFormula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Restoring the lost column at denominator fourteen · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Fourteen


/-- The added argument 2/14 is deliberately not a reduced fraction. -/
def two : Num 14 := ⟨2,by decide⟩

/-- Replacing 1/14 by 2/14 restores the full rank. -/
def repaired : Fin 3 → Num 14 := ![two,three,five]

/-- The three rows at 1, 3 and 5 are already sufficient to exhibit all
three independent directions. -/
theorem repaired_independent : LinearIndependent ℚ (weight ∘ repaired) := by
  let u := ZMod.unitOfCoprime 3 (show Nat.Coprime 3 14 by decide)
  let v := ZMod.unitOfCoprime 5 (show Nat.Coprime 5 14 by decide)
  have h1 : weight two 1 = 10 ∧ weight three 1 = 8 ∧ weight five 1 = 4 := by decide
  have h3 : weight two u = 2 ∧ weight three u = -4 ∧ weight five u = 12 := by decide
  have h5 : weight two v = -6 ∧ weight three v = 12 ∧ weight five v = -8 := by decide
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c h i
  have hh (w : (ZMod 14)ˣ) : c 0 * weight two w + c 1 * weight three w +
      c 2 * weight five w = 0 := by
    rw [Fin.sum_univ_three] at h
    exact congrFun h w
  have ha := hh 1
  have hb := hh u
  have hc := hh v
  rw [h1.1,h1.2.1,h1.2.2] at ha
  rw [h3.1,h3.2.1,h3.2.2] at hb
  rw [h5.1,h5.2.1,h5.2.2] at hc
  fin_cases i
  · change c 0 = 0
    linarith only [ha,hb,hc]
  · change c 1 = 0
    linarith only [ha,hb,hc]
  · change c 2 = 0
    linarith only [ha,hb,hc]
end Fourteen


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
