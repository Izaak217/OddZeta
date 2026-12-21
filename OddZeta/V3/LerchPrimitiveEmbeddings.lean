module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingAdic
public import OddZeta.TateActions
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.Algebra.AlgebraicCard
public import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Extending algebraic embeddings over the complex numbers · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


open Cardinal
open scoped Cardinal

/-- Extend a ring embedding across an algebraic field extension. -/
theorem extend_algebraic {R S T : Type} [CommRing R] [IsDomain R] [Field S] [Field T]
    [Algebra R S] [Module.IsTorsionFree R S] [Algebra.IsAlgebraic R S] [IsAlgClosed T]
    (f : R →+* T) (hf : Function.Injective f) :
    ∃ F : S →+* T, ∀ x, F (algebraMap R S x) = f x := by
  let := f.toAlgebra
  let : Module.IsTorsionFree R T := Module.isTorsionFree_iff_algebraMap_injective.mpr hf
  let F : S →ₐ[R] T := IsAlgClosed.lift
  exact ⟨F.toRingHom, F.commutes⟩



/-- It suffices to embed a transcendence basis as an independent family. -/
theorem extend_basis {K S T I : Type} [Field K] [Field S] [Field T] [IsAlgClosed T]
    [Algebra K S] [Algebra K T] {x : I → S} {y : I → T}
    (hx : IsTranscendenceBasis K x) (hy : AlgebraicIndependent K y) :
    ∃ F : S →+* T, ∀ u, F (algebraMap K S u) = algebraMap K T u := by
  let a := hx.1.aevalEquiv.symm
  let f := (MvPolynomial.aeval y).comp a.toAlgHom
  have hf : Function.Injective f := fun _ _ h ↦ a.injective (hy h)
  let := hx.isAlgebraic
  obtain ⟨F,hF⟩ := extend_algebraic (S := S) f.toRingHom hf
  refine ⟨F, fun u ↦ ?_⟩
  exact (hF (algebraMap K (Algebra.adjoin K (Set.range x)) u)).trans (f.commutes u)

/-- Relative embeddings by comparison of the two transcendence degrees. -/
theorem extend_large {K S T : Type} [Field K] [Field S] [Field T] [IsAlgClosed S] [IsAlgClosed T]
    [Algebra K S] [Algebra K T] (hK : #K ≤ ℵ₀) (hC : ℵ₀ < #S) (hT : #S ≤ #T) :
    ∃ F : S →+* T, ∀ x, F (algebraMap K S x) = algebraMap K T x := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K S
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis K T
  have hst : #s ≤ #t := by
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs hK hC,
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht hK (hC.trans_le hT)]
    exact hT
  obtain ⟨e⟩ : Nonempty (s ↪ t) := hst
  exact extend_basis hs (ht.1.comp e e.injective)

/-- Every embedding of the algebraic numbers in a complete algebraically closed
nontrivially normed field extends, as an abstract field embedding, to all complex numbers. -/
theorem extend_complex {T : Type} [NontriviallyNormedField T] [CompleteSpace T] [IsAlgClosed T]
    (g : AlgNumbers →+* T) :
    ∃ F : ℂ →+* T, ∀ x : AlgNumbers, F (x : ℂ) = g x := by
  let := g.toAlgebra
  have hK : #AlgNumbers ≤ ℵ₀ := by
    apply le_trans _ (Algebraic.countable ℚ ℂ).le_aleph0
    exact ⟨⟨fun x ↦ ⟨x.val,mem_algebraicClosure_iff.mp x.property⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun z : {x : ℂ // IsAlgebraic ℚ x} ↦ z.val) h)⟩⟩
  exact extend_large hK (aleph0_lt_continuum.trans_eq mk_complex.symm)
    (mk_complex.trans_le (continuum_le_cardinal_of_nontriviallyNormedField T))

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
