module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaToricMoments
public import OddZeta.V3.LegendreCMTransfer



/-! # Every independent selection of rational Gamma weights · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GammaToric


open Finset GammaWeight Period
open scoped Classical

variable {N : ℕ} {I : Type} [Fintype I] {B : IntermediateField ℚ ℂ}

open Beta
variable [NeZero N]

/-- At every numerator the actual Laurent expression has precisely
twice the claimed odd Gamma weight. -/
theorem gamma_symbol (a : Num N) : rational (exponent a) = (2:ℚ) • weight a := by
  funext u
  simp only [rational,exponent_symbol,Int.cast_mul,Int.cast_ofNat,Pi.smul_apply,
    smul_eq_mul,weight]

omit [Fintype I] in
/-- There is no independence assumption on values at this level. -/
theorem gamma_weights (a : I → Num N) (hi : LinearIndependent ℚ (fun i => weight (a i))) :
    LinearIndependent ℚ (fun i => rational (exponent (a i))) := by
  simp_rw [gamma_symbol]
  exact hi.units_smul (fun _ => Units.mk0 (2:ℚ) two_ne_zero)

/-- Every independent selection of rational Gamma weights yields
an independent list over the old field. Includes imprimitive arguments. -/
theorem gamma_lower (hN : 2 ≤ N) (h : Available B N) (a : I → Num N)
    (hi : LinearIndependent ℚ (fun i => weight (a i))) :
    AlgebraicIndependent B (fun i => gamma (a i)) := by
  have hv := independent hN h (fun i => exponent (a i)) (gamma_weights a hi)
  refine Legendre.Shared.transfer hv ?_
  intro i
  simp only [period,beta_monomial]
  let U := generated B (fun i => gamma (a i))
  have hm : gamma (a i) ∈ U := IntermediateField.subset_adjoin B _ ⟨i,rfl⟩
  exact isAlgebraic_algebraMap (A := ℂ)
    (⟨_,U.pow_mem hm (2*N)⟩ : U)

end OddZeta.V3.GammaToric

#lint+ docBlameThm
