module

import Batteries.Tactic.Lint
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! # Polynomial independence under rectangular row maps · v3.0.0

Only linear independence of the coefficient rows is needed. The number of input columns
is finite. No choice of a square invertible submatrix, and no independence hypothesis on
the output values, is part of the test.
-/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset MvPolynomial

variable {K A I J : Type*} [Field K] [CommRing A] [Algebra K A] [Fintype J]
  {x : J → A} {M : I → J → K}

/-- The row system admits simultaneous solutions with values in any vector space.
This is used below with a polynomial target. -/
theorem rows_surjective {V : Type*} [AddCommGroup V] [Module K V]
    (hM : LinearIndependent K M) (y : I → V) :
    ∃ v : J → V, ∀ i, ∑ j, M i j • v j = y i := by
  classical
  obtain ⟨L, hL⟩ := (Finsupp.linearCombination K M).exists_leftInverse_of_injective
    (linearIndependent_iff_ker.mp hM)
  let T := (Finsupp.linearCombination K y).comp L
  refine ⟨fun j => T (Pi.single j 1), fun i => ?_⟩
  have he : (∑ j, M i j • (Pi.single j 1 : J → K)) = M i := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  have hMi : L (M i) = Finsupp.single i 1 := by
    have ht := DFunLike.congr_fun hL (Finsupp.single i 1)
    simpa only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
      LinearMap.id_apply] using ht
  simp only [← map_smul, ← map_sum, he, T, LinearMap.comp_apply, hMi,
    Finsupp.linearCombination_single, one_smul]

/-- A full-row-rank affine system applied to algebraically independent coordinates
again gives algebraically independent coordinates. -/
theorem algebraicIndependent_affine_rows (hx : AlgebraicIndependent K x)
    (hM : LinearIndependent K M) (a : I → K) :
    AlgebraicIndependent K (fun i => algebraMap K A (a i) + ∑ j, M i j • x j) := by
  let f : I → MvPolynomial J K := fun i => C (a i) + ∑ j, M i j • X j
  obtain ⟨g, hg⟩ := rows_surjective hM (fun i => (X i - C (a i) : MvPolynomial I K))
  have hinv : (aeval g).comp (aeval f) = AlgHom.id K (MvPolynomial I K) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, aeval_X, f, map_add, aeval_C, map_sum, map_smul,
      hg, algebraMap_eq, AlgHom.id_apply, add_sub_cancel]
  have hval : (aeval (R := K) x).comp (aeval f) =
      aeval (R := K) (fun i => algebraMap K A (a i) + ∑ j, M i j • x j) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, aeval_X, f, map_add, aeval_C, map_sum, map_smul]
  rw [AlgebraicIndependent, ← hval]
  have hf : Function.Injective (aeval (R := K) f) := by
    intro p q h
    have he : ((aeval g).comp (aeval f)) p = ((aeval g).comp (aeval f)) q :=
      congrArg (aeval (R := K) g) h
    rw [hinv] at he
    exact he
  intro p q h
  exact hf (hx h)

/-- Full row rank preserves polynomial independence for every rectangular coefficient matrix. -/
theorem algebraicIndependent_rows (hx : AlgebraicIndependent K x)
    (hM : LinearIndependent K M) :
    AlgebraicIndependent K (fun i => ∑ j, M i j • x j) := by
  simpa only [map_zero, zero_add] using algebraicIndependent_affine_rows hx hM (fun _ => 0)

/-- For independent inputs, row rank is the exact test for polynomial independence
of the selected linear combinations. -/
theorem algebraicIndependent_rows_iff (hx : AlgebraicIndependent K x) :
    AlgebraicIndependent K (fun i => ∑ j, M i j • x j) ↔ LinearIndependent K M := by
  refine ⟨fun h => ?_, algebraicIndependent_rows hx⟩
  exact LinearIndependent.of_comp (Fintype.linearCombination K x) h.linearIndependent

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
