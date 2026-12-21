module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchSelection
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact finite matrices for arbitrary families of algebraic readings · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Canonical

open Finset
open scoped Classical

open Submodule

variable {I P V : Type} [Fintype I] [AddCommGroup V] [Module AlgNumbers V]

/-- A faithful system of readings of the column vectors, with algebraic
entries on the list under consideration. The index set need not be finite. -/
structure Readings (A : I → V) (P : Type) where
  /-- Linear coordinates of the ambient vector space. -/
  read : V →ₗ[AlgNumbers] (P → ℂ)
  /-- Zero readings imply zero vector. -/
  injective : Function.Injective read
  /-- The entries of these particular columns are algebraic. -/
  algebraic : ∀ i p, read (A i) p ∈ AlgNumbers

namespace Readings

variable {A : I → V} (T : Readings A P)

/-- One row with its coefficients in the algebraic numbers. -/
def row (p : P) (i : I) : AlgNumbers := ⟨T.read (A i) p,T.algebraic i p⟩

/-- The row space is finite even when the index set of readings is infinite. -/
theorem exists_rows : Nonempty (Selection T.row) := by
  obtain ⟨f,hf,hs,hi⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq AlgNumbers (Set.range T.row)
  choose b hb using hf
  have he : T.row ∘ b = f := funext hb
  exact ⟨⟨b,he.symm ▸ hi,he.symm ▸ hs⟩⟩

/-- A maximal independent list of actual rows, not linear combinations of rows. -/
def rows : Selection T.row := Classical.choice T.exists_rows

/-- A finite matrix with all the original labels as column indices. -/
def matrix (i : I) (j : Fin (columnRank T.row)) : AlgNumbers := T.row (T.rows.pick j) i

/-- Testing a linear combination of columns on one row. -/
def dot (c : I → AlgNumbers) : (I → AlgNumbers) →ₗ[AlgNumbers] AlgNumbers :=
  ∑ i, c i • LinearMap.proj i

/-- The tests are the usual dot products in the algebraic numbers. -/
theorem dot_apply (c x : I → AlgNumbers) : dot c x = ∑ i, c i * x i := by
  simp only [dot,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]

/-- Vanishing in the original vector space is equivalent to the full collection
of unsampled linear equations. -/
theorem all_rows (c : I → AlgNumbers) :
    (∑ i, c i • A i) = 0 ↔ ∀ p, dot c (T.row p) = 0 := by
  rw [← T.injective.eq_iff,map_zero,map_sum,funext_iff]
  refine forall_congr' fun p ↦ ?_
  rw [← (algebraMap AlgNumbers ℂ).injective.eq_iff,dot_apply,
    map_zero,map_sum,Finset.sum_apply,Pi.zero_apply]
  simp only [map_mul,map_smul,Pi.smul_apply]
  rfl

/-- It suffices to test the chosen finite list of actual coordinates. -/
theorem finite_rows (c : I → AlgNumbers) :
    (∀ p, dot c (T.row p) = 0) ↔ ∀ j, dot c (T.row (T.rows.pick j)) = 0 := by
  refine ⟨fun h j ↦ h _,fun h p ↦ ?_⟩
  have hs : span AlgNumbers (Set.range (T.row ∘ T.rows.pick)) ≤ LinearMap.ker (dot c) := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact h j
  rw [T.rows.spans] at hs
  exact hs (subset_span ⟨p,rfl⟩)

/-- The finite and infinite lists have exactly the same algebraic linear relations. -/
theorem relations (c : I → AlgNumbers) :
    (∑ i, c i • A i) = 0 ↔ (∑ i, c i • T.matrix i) = 0 := by
  rw [T.all_rows,T.finite_rows,funext_iff]
  refine forall_congr' fun j ↦ ?_
  simp only [dot_apply,matrix,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]

/-- The criterion may be tested by the finite algebraic matrix. -/
theorem independent :
    LinearIndependent AlgNumbers A ↔ LinearIndependent AlgNumbers T.matrix := by
  rw [Fintype.linearIndependent_iff,Fintype.linearIndependent_iff]
  simp_rw [T.relations]

/-- The finite matrix recovers the rank, including the case of an empty list. -/
theorem rank : columnRank A = columnRank T.matrix := by
  have he : LinearMap.ker (Fintype.linearCombination AlgNumbers A) =
      LinearMap.ker (Fintype.linearCombination AlgNumbers T.matrix) := by
    ext c
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    exact T.relations c
  rw [columnRank,columnRank,← Fintype.range_linearCombination,← Fintype.range_linearCombination]
  have hs := (Fintype.linearCombination AlgNumbers A).finrank_range_add_finrank_ker
  rw [he] at hs
  exact Nat.add_right_cancel
    (hs.trans (Fintype.linearCombination AlgNumbers T.matrix).finrank_range_add_finrank_ker.symm)

end Readings

end OddZeta.V3.Lerch.Canonical
end

#lint+ docBlameThm
