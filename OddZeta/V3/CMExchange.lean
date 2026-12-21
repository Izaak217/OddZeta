module

import Batteries.Tactic.Lint
public import OddZeta.V3.CMPeriods
public import OddZeta.V3.CMTest
public import OddZeta.V3.LegendreCMTransfer



/-! # The common base for the remaining systems · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.CM

open Beta Legendre
variable {B : IntermediateField ℚ ℂ}

/-- Joint Gamma pair over any coefficient field containing pi for which
the CM comparisons exist with triangular old coefficients. -/
theorem gamma_independent (hp : (Real.pi:ℂ) ∈ B) (data : ∀ N, Nonempty (Cover B periods N)) :
    AlgebraicIndependent B gammaPair :=
  Shared.transfer (independent periods data) (period_algebraic hp)

/-- Equivalence in *every* subsequent extension. The geometric argument
only needs the actual CM path periods as old coordinates. -/
theorem same_base (hp : (Real.pi:ℂ) ∈ B) {J : Type} (z : J → ℂ) :
    AlgebraicIndependent (generated B periods) z ↔
    AlgebraicIndependent (generated B gammaPair) z :=
  ⟨fun h => Shared.tower h (gamma_algebraic hp),fun h => Shared.tower h (period_algebraic hp)⟩

end OddZeta.V3.CM

#lint+ docBlameThm
