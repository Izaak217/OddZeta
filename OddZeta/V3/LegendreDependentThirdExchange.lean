module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdTests
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Dependent third-kind values · v3.0.2

A finite free family over the enlarged field does not change the
relative transcendence degree of any residual family. No independence
or finite indexing of the latter is required.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Forms Forms.Abel Beta
open scoped Classical

namespace Kernel

variable {E : Type} [Field E] [Algebra E ℂ] {U V : Type}

/-- Adjoining two families in succession, with the degrees recorded
over the original ground field. -/
theorem sum_degree (E : Type) [Field E] [Algebra E ℂ] (y : U → ℂ) (z : V → ℂ) :
    Algebra.trdeg E (generated E y) +
      Algebra.trdeg (generated E y) (generated (generated E y) z) =
      Algebra.trdeg E ((generated (generated E y) z).restrictScalars E) := by
  let K := generated E y
  let W := generated K z
  have : IsScalarTower E K W := .of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul K W := (faithfulSMul_iff_algebraMap_injective K W).mpr
    (algebraMap K W).injective
  exact trdeg_add_eq E K (A := W)

/-- Cancellation of the finite free family in the two orders of adjunction. -/
theorem exchange [Fintype U] {y : U → ℂ} {z : V → ℂ}
    (h : AlgebraicIndependent (generated E z) y) :
    Algebra.trdeg (generated E y) (generated (generated E y) z) =
      Algebra.trdeg E (generated E z) := by
  have hi : AlgebraicIndependent E y :=
    h.restrictScalars (algebraMap E (generated E z)).injective
  have he := sum_degree E y z
  have hf : (generated (generated E y) z).restrictScalars E =
      (generated (generated E z) y).restrictScalars E := by
    unfold generated
    rw [IntermediateField.adjoin_adjoin_comm]
  rw [hf] at he
  have hh := he.trans (sum_degree E z y).symm
  rw [(independent_iff_trdeg E _).mp hi,(independent_iff_trdeg _ _).mp h,
    Cardinal.mk_fintype,add_comm] at hh
  exact (Cardinal.add_nat_inj _).mp hh

end Kernel

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
