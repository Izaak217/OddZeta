module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticRelations
public import OddZeta.V3.PeriodColumns
public import Mathlib.LinearAlgebra.Dimension.Free

/-! # A single rational frame for all compact comparisons · v3.0.0

The quotient is formed on the rational compact group. Its chosen
columns can then be read by polynomial functions over any field of
characteristic zero.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open GeneralMotion (Regular)
open scoped Classical

variable {D V₀ C : Type} [Fintype D] [AddCommGroup V₀] [Module ℚ V₀]
    {degree : D → ℕ}

/-- Marked basis of the rational quotient of padded matrix words. -/
structure Frame (R : Words ℚ V₀ degree) (S₀ : Set (End ℚ V₀)) (C : Type) where
  /-- Basis after removing all functional identities on the compact group. -/
  basis : Basis C ℚ ((D → ℚ) ⧸ R.relations S₀)
  /-- Chosen rational lifts of the quotient basis. -/
  lift : C → D → ℚ
  /-- Each chosen column projects to its specified basis vector. -/
  chosen : ∀ i, (R.relations S₀).mkQ (lift i) = basis i

namespace Frame

/-- A finite frame exists for every choice of the word family and rational locus. -/
def standard (R : Words ℚ V₀ degree) (S₀ : Set (End ℚ V₀)) :
    Frame R S₀ (Fin (finrank ℚ ((D → ℚ) ⧸ R.relations S₀))) := by
  let B := finBasis ℚ ((D → ℚ) ⧸ R.relations S₀)
  have h := LinearMap.range_eq_top.mp (R.relations S₀).range_mkQ
  exact ⟨B,fun i => (h (B i)).choose,fun i => (h (B i)).choose_spec⟩

variable {R : Words ℚ V₀ degree} {S₀ : Set (End ℚ V₀)} (E : Frame R S₀ C)

/-- Coordinates of a raw word after padding and rational projection. -/
def project (d : D) (i : C) : ℚ :=
  E.basis.repr ((R.relations S₀).mkQ (Pi.single d 1)) i

/-- A raw word differs from its expression in the frame by a functional identity. -/
theorem relation [Fintype C] (d : D) :
    Pi.single d 1 - ∑ i, E.project d i • E.lift i ∈ R.relations S₀ := by
  suffices (R.relations S₀).mkQ (Pi.single d 1 - ∑ i, E.project d i • E.lift i) = 0 by
    exact (show LinearMap.ker (R.relations S₀).mkQ ≤ R.relations S₀ from
      (R.relations S₀).ker_mkQ.le) this
  rw [map_sub,sub_eq_zero,map_sum]
  simp only [map_smul,E.chosen,project]
  exact (E.basis.sum_repr _).symm

/-- The reduced rational rows span the entire dual of the quotient. -/
theorem total [Fintype C] :
    Submodule.span ℚ (Set.range fun s : S₀ => fun i => R.value s.val (E.lift i)) = ⊤ := by
  rw [Period.total_iff]
  intro c hc i
  apply Fintype.linearIndependent_iff.mp E.basis.linearIndependent c _ i
  have h : ∑ i, c i • E.lift i ∈ R.relations S₀ := by
    apply (R.mem_relations S₀ _).mpr
    intro s hs
    simp only [map_sum,map_smul,smul_eq_mul]
    exact hc ⟨s,hs⟩
  have he : (R.relations S₀).mkQ (∑ i, c i • E.lift i) = 0 := by
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact h
  simpa only [map_sum,map_smul,E.chosen] using he

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (W : Words K V degree)

/-- The same rational lifts give the compact row in each realization. -/
def reduced (m : End K V) (i : C) : K :=
  W.value m (fun d => (E.lift i d : K))

/-- Regularity holds before restriction to the compact group. -/
theorem reduced_regular (i : C) : Regular (fun m => E.reduced W m i) :=
  W.value_regular _

/-- Each linear test of the reduced row comes from one coefficient
vector in the original list of padded words. -/
theorem test [Fintype C] (c : C → K) (m : End K V) :
    (∑ i, c i * E.reduced W m i) =
      W.value m (∑ i, c i • fun d => (E.lift i d : K)) := by
  simp only [map_sum,map_smul,smul_eq_mul,reduced]

end Frame
end OddZeta.V3.Symplectic

#lint+ docBlameThm
