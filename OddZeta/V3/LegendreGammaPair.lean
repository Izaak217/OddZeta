module

import Batteries.Tactic.Lint
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreGammaPair · v3.0.0

The two common Gamma values in the CM period order (four, three).
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


/-- The common Gamma entries, first at 1/4 and then at 1/3. -/
def gammaPair : Fin 2 → ℂ := ![(Real.Gamma (1/4):ℂ),(Real.Gamma (1/3):ℂ)]


end OddZeta.V3.Legendre

#lint+ docBlameThm
