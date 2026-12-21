module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdClasses
public import OddZeta.V3.RowDescent
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Dependent third-kind values · v3.0.2

Tests for first-order translations modulo the specified old space.
The row expansions are the arithmetic comparison inputs for the
logarithmic directions, kept separate from the elliptic tests.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Forms Forms.Abel Beta
open scoped Classical

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)] {s : D.Selection}
variable {g : Differential s} {H : Submodule AlgNumbers ℂ}
    {B E : IntermediateField ℚ ℂ}
variable {G K : Type} [Group G] [Field K] {R : RowTheory G K}

/-- Translation by a functional annihilating the old logarithmic classes. -/
def Complement.move (c : Complement g H) (f : (ℂ ⧸ H) →ₗ[AlgNumbers] ℂ) (a : c.W) : ℂ :=
  c.w a + f (H.mkQ (c.w a))

/-- The quotient basis intrinsically gives all independent translations. -/
theorem Complement.surjective (c : Complement g H) : Function.Surjective c.move := by
  intro y
  have hi : LinearIndependent AlgNumbers (H.mkQ ∘ c.w) := c.independent
  obtain ⟨L,hL⟩ := (Finsupp.linearCombination AlgNumbers (H.mkQ ∘ c.w)).exists_leftInverse_of_injective
    (linearIndependent_iff_ker.mp hi)
  refine ⟨(Finsupp.linearCombination AlgNumbers (y - c.w)).comp L,?_⟩
  funext a
  have ha : L (H.mkQ (c.w a)) = Finsupp.single a 1 := by
    have he := DFunLike.congr_fun hL (Finsupp.single a 1)
    simpa only [LinearMap.comp_apply,LinearMap.id_apply,Finsupp.linearCombination_single,
      one_smul,Function.comp_apply] using he
  simp only [move,LinearMap.comp_apply,ha,Finsupp.linearCombination_single,one_smul,
    Pi.sub_apply,add_sub_cancel]

/-- First-order independence over the early field from the fixed-line
test and arithmetic presentation of the quotient translations. -/
theorem Complement.kummer (c : Complement g H) (test : R.FixedLine)
    (present : RowExpansion R E c.w c.move) : AlgebraicIndependent E c.w := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  apply MvPolynomial.map_injective (algebraMap E ℂ) (algebraMap E ℂ).injective
  apply MvPolynomial.funext
  intro x
  rw [MvPolynomial.eval_map,map_zero,map_zero]
  obtain ⟨f,rfl⟩ := c.surjective x
  exact propagate test present p hp f

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
