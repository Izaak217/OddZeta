module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreLogBridgeField
public import OddZeta.V3.LerchProducts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Legendre logarithmic quotient · v3.0.3

A Kummer presentation over finite parts of the old family is required
only for algebraically linearly independent formal classes modulo Λ.
The resulting comparison proves independence of the actual evaluations.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.LogBridge

open Lerch Lerch.Primitive
open scoped Classical TensorProduct

variable {I : Type}

/-- The common formal logarithmic quotient. -/
abbrev Residue := V ⧸ prior

/-- The quotient of actual readings, including the common Tate ambiguity. -/
abbrev Evaluated := ℂ ⧸ known

/-- Translation of readings by a functional annihilating Λ. -/
def move (x : I → V) (f : Residue →ₗ[AlgNumbers] ℂ) (i : I) : ℂ :=
  reading (x i) + f (prior.mkQ (x i))

/-- Every tuple occurs as a translate for independent quotient classes. -/
theorem surjective {x : I → V} (hi : LinearIndependent AlgNumbers (prior.mkQ ∘ x)) :
    Function.Surjective (move x) := by
  intro y
  obtain ⟨L,hL⟩ :=
    (Finsupp.linearCombination AlgNumbers (prior.mkQ ∘ x)).exists_leftInverse_of_injective
      (linearIndependent_iff_ker.mp hi)
  refine ⟨(Finsupp.linearCombination AlgNumbers (y - reading ∘ x)).comp L,?_⟩
  funext a
  have ha : L (prior.mkQ (x a)) = Finsupp.single a 1 := by
    have he := DFunLike.congr_fun hL (Finsupp.single a 1)
    simpa only [LinearMap.comp_apply,LinearMap.id_apply,Finsupp.linearCombination_single,
      one_smul,Function.comp_apply] using he
  simp only [move,LinearMap.comp_apply,ha,Finsupp.linearCombination_single,one_smul,
    Pi.sub_apply,Function.comp_apply,add_sub_cancel]

/-- The finite marked arithmetic comparison. Each old label denotes one
whole observation, including each Fourier row of weight one. This is the
same tensor product and fixed-line test as for the existing Lerch stages. -/
def Comparison : Prop :=
  ∀ (I : Type) [Fintype I] (x : I → V), LinearIndependent AlgNumbers (prior.mkQ ∘ x) →
    ∀ (s : Finset BaseIndex) (n : ℕ),
      Products.Checked (Products.joint baseValues s (reading ∘ x))
        (Products.joint baseValues s ∘ move x) n

/-- Relative independence over the old logarithmic field, with the
finite denominator clearing and coefficient tests handled by Products. -/
theorem Comparison.independent (c : Comparison) [Fintype I] {x : I → V}
    (hi : LinearIndependent AlgNumbers (prior.mkQ ∘ x)) :
    AlgebraicIndependent baseField (reading ∘ x) :=
  Products.independent baseValues (fun a : baseField => a.property) _
    (fun s n => ⟨_,move x,surjective hi,c I x hi s n⟩)

/-- No nonzero projected vector can have a reading in the old field.
Only the singleton instance of the Kummer tests is used. -/
theorem Comparison.reflect (c : Comparison) {x : V} (hx : reading x ∈ baseField) :
    x ∈ prior := by
  by_contra h
  have hn : prior.mkQ x ≠ 0 := fun hz => h ((Submodule.Quotient.mk_eq_zero prior).mp hz)
  have hi : LinearIndependent AlgNumbers (prior.mkQ ∘ fun _ : Unit => x) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha i
    have he : a () • prior.mkQ x = 0 := by simpa using ha
    cases i
    exact (smul_eq_zero.mp he).resolve_right hn
  exact (c.independent hi).transcendental () (isAlgebraic_algebraMap (⟨_,hx⟩ : baseField))

/-- Algebraic readings modulo old evaluations and the Tate line. -/
def realize : Residue →ₗ[AlgNumbers] Evaluated :=
  prior.liftQ (known.mkQ.comp reading) (fun _ hx =>
    (Submodule.Quotient.mk_eq_zero known).mpr (read_mem hx))

/-- Agreement on a representative. -/
theorem realize_mk (x : V) : realize (prior.mkQ x) = known.mkQ (reading x) := rfl

/-- The comparison proves faithfulness of the actual logarithmic
quotient. No separate theorem on linear forms in logarithms is needed. -/
theorem Comparison.injective (c : Comparison) : Function.Injective realize := by
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.ker_liftQ_eq_bot
  intro x hx
  exact c.reflect (known_mem _ ((Submodule.Quotient.mk_eq_zero known).mp hx))

end OddZeta.V3.Legendre.LogBridge
end

#lint+ docBlameThm
