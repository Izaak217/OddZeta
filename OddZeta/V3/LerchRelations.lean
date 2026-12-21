module

import Batteries.Tactic.Lint
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Elimination of polynomially known coordinates · v3.0.0

The reduction is valid for infinite lists. The kernel computation uses the quotient by the
displayed generators, so it does not require a finite presentation or a monomial ordering.
-/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open MvPolynomial

variable {K A I J : Type*} [Field K] [CommRing A] [Algebra K A]
    {x : J → A} {y : I → A}

/-- Substitution leaves the free coordinates untouched and eliminates the known ones. -/
def reduceKnown (p : I → MvPolynomial J K) :
    MvPolynomial (I ⊕ J) K →ₐ[K] MvPolynomial J K := aeval (Sum.elim p X)

/-- Subtract the known expressions from their respective variables. -/
def knownRelations (p : I → MvPolynomial J K) : I → MvPolynomial (I ⊕ J) K :=
  fun i => X (Sum.inl i) - rename Sum.inr (p i)

/-- Reducing all known coordinates has precisely the ideal of the displayed differences
as its kernel, without conditions on the polynomial expressions. -/
theorem ker_reduceKnown (p : I → MvPolynomial J K) :
    RingHom.ker (reduceKnown p) = Ideal.span (Set.range (knownRelations p)) := by
  let L := Ideal.span (Set.range (knownRelations p))
  let q := Ideal.Quotient.mkₐ K L
  have hq : q = (q.comp (rename Sum.inr)).comp (reduceKnown p) := by
    apply MvPolynomial.algHom_ext
    rintro (i | j)
    · simp only [AlgHom.comp_apply, reduceKnown, aeval_X, Sum.elim_inl]
      apply Ideal.Quotient.eq.mpr
      exact Ideal.subset_span ⟨i, rfl⟩
    · simp only [AlgHom.comp_apply, reduceKnown, aeval_X, Sum.elim_inr, rename_X]
  apply le_antisymm
  · intro f hf
    rw [RingHom.mem_ker] at hf
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q f = 0
    rw [hq, AlgHom.comp_apply, hf, map_zero]
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have h : (reduceKnown p).comp (rename Sum.inr) = AlgHom.id K (MvPolynomial J K) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp only [AlgHom.comp_apply, rename_X, reduceKnown, aeval_X, Sum.elim_inr, AlgHom.id_apply]
    have hp : reduceKnown p (rename Sum.inr (p i)) = p i := DFunLike.congr_fun h (p i)
    change reduceKnown p (knownRelations p i) = 0
    rw [knownRelations, map_sub, hp, reduceKnown, aeval_X, Sum.elim_inl,
      sub_self]

/-- Under independence of the free list, a polynomial vanishes on the original list
exactly when its substitution reduces to zero. -/
theorem aeval_eq_zero_iff_reduceKnown (hx : AlgebraicIndependent K x)
    {p : I → MvPolynomial J K} (hy : ∀ i, y i = aeval x (p i))
    (f : MvPolynomial (I ⊕ J) K) :
    aeval (Sum.elim y x) f = 0 ↔ reduceKnown p f = 0 := by
  have h : aeval (R := K) (Sum.elim y x) = (aeval x).comp (reduceKnown p) := by
    apply MvPolynomial.algHom_ext
    rintro (i | j) <;>
      simp only [AlgHom.comp_apply, reduceKnown, aeval_X, Sum.elim_inl, Sum.elim_inr, hy]
  rw [h, AlgHom.comp_apply, ← map_zero (aeval (R := K) x), hx.eq_iff]

/-- The full relation ideal after adjoining known coordinates to an independent list. -/
theorem ker_aeval_known (hx : AlgebraicIndependent K x)
    {p : I → MvPolynomial J K} (hy : ∀ i, y i = aeval x (p i)) :
    RingHom.ker (aeval (R := K) (Sum.elim y x)) =
      Ideal.span (Set.range (knownRelations p)) := by
  rw [← ker_reduceKnown]
  ext f
  rw [RingHom.mem_ker, RingHom.mem_ker, aeval_eq_zero_iff_reduceKnown hx hy]

/-- Constant exceptions are handled by subtraction over any coefficient field. -/
theorem ker_aeval_constants (hx : AlgebraicIndependent K x)
    (c : I → K) (hy : ∀ i, y i = algebraMap K A (c i)) :
    RingHom.ker (aeval (R := K) (Sum.elim y x)) =
      Ideal.span (Set.range (fun i => X (Sum.inl i) - C (c i) : I → MvPolynomial (I ⊕ J) K)) := by
  have hp (i) : y i = aeval x (C (c i) : MvPolynomial J K) := by rw [aeval_C, hy]
  rw [ker_aeval_known hx hp]
  unfold knownRelations
  simp only [rename_C]

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
