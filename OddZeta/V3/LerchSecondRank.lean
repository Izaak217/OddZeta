module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchLowRank

/-! # The lower weight-two rank in actual alternating coordinates · v3.0.0

Use an algebraic coordinate realization of the exterior space, then extend the rank
of the selected columns to the complex scalars used by the bracket test.
-/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open scoped Classical
open Symbols

variable {V P W T : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {J : Finset Index} {D : Places V P} {E : D.Exterior W}

/-- Evaluate a coordinate of the exterior pairing on an ordinary alternating test.
Only the actual pairs of endpoint arguments occur in the hypotheses. -/
structure ExteriorCoordinates {V P W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {D : Places V P} (E : D.Exterior W) where
  /-- An algebraic coordinate list, possibly infinite. -/
  T : Type
  /-- Faithful linear coordinates of the exterior space. -/
  coord : W →ₗ[ℂ] (T → ℂ)
  /-- No exterior direction is lost. -/
  injective : Function.Injective coord
  /-- Each coordinate corresponds to an actual length-two test. -/
  test : T → Test V ℂ 0
  /-- The evaluation fixes the sign and the normalization. -/
  paired : ∀ x, EndpointArgument x → ∀ t,
    coord (-E.pair (D.v (1 - x)) (D.v x)) t =
      symbol (-D.v (1 - x)) (D.v x) (test t)
  /-- The underlying coordinate presentation is over the algebraic numbers. -/
  algebraic : ∀ x, EndpointArgument x → ∀ t,
    symbol (-D.v (1 - x)) (D.v x) (test t) ∈ AlgNumbers

/-- At every selected second-order endpoint the analytic row on exterior classes
is exactly the normalized matrix column. -/
theorem sample_matrixTwo (E : D.Exterior W) (i : lowPart J 2) :
    i.val.sample (fun x => -E.pair (D.v (1 - x)) (D.v x)) =
      matrixTwo J D.v E.pair i := by
  have hi : i.val.Low 2 := (Finset.mem_filter.mp i.property).2
  rw [i.val.sample_low hi le_rfl]
  exact endpointSymbol_two D.bracket E.pair E.alternating i.val.hp.one_lt i.val.h i.val.χ

/-- Every coordinate of the normalized second matrix is an ordinary symbol evaluation. -/
theorem ExteriorCoordinates.apply (C : ExteriorCoordinates E) (i : lowPart J 2) (t : C.T) :
    C.coord (matrixTwo J D.v E.pair i) t = regularSymbol D.v i.val (C.test t) := by
  have hi : i.val.Low 2 := (Finset.mem_filter.mp i.property).2
  rw [← sample_matrixTwo, Index.map_sample, regularSymbol, Index.sample_low _ hi le_rfl,
    Index.sample_low _ hi le_rfl, ← Index.evaluate_eq, ← Index.evaluate_eq,
    Index.evaluate, Index.evaluate, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Pi.smul_apply, Function.comp_apply, C.paired _ (i.val.argument_mem b)]

/-- Algebraicity of the alternating test after taking all phases in the row. -/
theorem ExteriorCoordinates.column_mem (C : ExteriorCoordinates E) (i : lowPart J 2)
    (t : C.T) : C.coord (matrixTwo J D.v E.pair i) t ∈ AlgNumbers := by
  have hi : i.val.Low 2 := (Finset.mem_filter.mp i.property).2
  rw [C.apply, regularSymbol, i.val.sample_low hi le_rfl, ← i.val.evaluate_eq, Index.evaluate]
  exact sum_mem fun b _ => mul_mem (i.val.weight 2 b).property
    (C.algebraic _ (i.val.argument_mem b) t)

/-- The selected second-order endpoint columns give linearly independent actual
bracket functions, before adjoining nonendpoint rows. -/
theorem ExteriorCoordinates.independent (C : ExteriorCoordinates E)
    (B : Selection (matrixTwo J D.v E.pair)) :
    LinearIndependent ℂ (fun j => fun t : Test V ℂ 0 => regularSymbol D.v (B.pick j).val t) := by
  have hi : LinearIndependent AlgNumbers
      (fun j => C.coord (matrixTwo J D.v E.pair (B.pick j))) :=
    B.independent.map' (C.coord.restrictScalars AlgNumbers)
      (LinearMap.ker_eq_bot.mpr C.injective)
  have he := extend_column_rank (fun j => C.column_mem (B.pick j)) hi
  have hf : (fun j => C.coord (matrixTwo J D.v E.pair (B.pick j))) =
      fun j t => regularSymbol D.v (B.pick j).val (C.test t) := by
    funext j t
    exact C.apply _ _
  rw [hf] at he
  exact LinearIndependent.of_comp (LinearMap.funLeft ℂ ℂ C.test) he

/-- A rotation test annihilating the abelian pairs also annihilates their complete
phase rows. -/
theorem regularSymbol_zero_of_abelian {v : ℂ → V} {t : Test V ℂ 0}
    (h : ∀ x, EndpointArgument x → symbol (-v (1 - x)) (v x) t = 0)
    (i : lowPart J 2) : regularSymbol v i.val t = 0 := by
  have hi : i.val.Low 2 := (Finset.mem_filter.mp i.property).2
  rw [regularSymbol, i.val.sample_low hi le_rfl, ← i.val.evaluate_eq, Index.evaluate]
  apply Finset.sum_eq_zero
  intro b _
  rw [h _ (i.val.argument_mem b), smul_zero]

/-- The regular positions of order two. All lie off both endpoints. -/
abbrev RegularSecond (J : Finset Index) := {j : regularPart J // j.val.k = 2}

/-- Place the regular order-two positions and the second selected basis in the full
grade of order two. -/
def secondLabels (A : Selection (matrixOne J (D.diff ∘ D.v)))
    (B : Selection (matrixTwo J D.v E.pair)) :
    RegularSecond J ⊕ Fin (columnRank (matrixTwo J D.v E.pair)) →
      Grade (selectedWeight A B) 2 :=
  Sum.elim (fun i => ⟨.inl i.val, i.property⟩)
    (fun j => ⟨.inr (.inr j), by
      have h : (B.pick j).val.Low 2 := (Finset.mem_filter.mp (B.pick j).property).2
      exact h.2⟩)

/-- This partition exhausts the second grade with no repetition. -/
theorem secondLabels_bijective (A : Selection (matrixOne J (D.diff ∘ D.v)))
    (B : Selection (matrixTwo J D.v E.pair)) :
    Function.Bijective (secondLabels A B) := by
  constructor
  · rintro (i | j) (i' | j') h
    · have he : Sum.inl i.val = (Sum.inl i'.val : Labels J D E) :=
        congrArg (fun t : Grade (selectedWeight A B) 2 => t.val) h
      exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj he))
    · have he : Sum.inl i.val = (Sum.inr (.inr j') : Labels J D E) :=
        congrArg (fun t : Grade (selectedWeight A B) 2 => t.val) h
      contradiction
    · have he : Sum.inr (.inr j) = (Sum.inl i'.val : Labels J D E) :=
        congrArg (fun t : Grade (selectedWeight A B) 2 => t.val) h
      contradiction
    · have he : Sum.inr (.inr j) = (Sum.inr (.inr j') : Labels J D E) :=
        congrArg (fun t : Grade (selectedWeight A B) 2 => t.val) h
      exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj he))
  · rintro ⟨i | j | k, h⟩
    · exact ⟨.inl ⟨i, h⟩, rfl⟩
    · have ht : (A.pick j).val.Low 1 := (Finset.mem_filter.mp (A.pick j).property).2
      exact ((by decide : (1 : ℕ) ≠ 2) (ht.2.symm.trans h)).elim
    · exact ⟨.inr k, rfl⟩

/-- The selected order-two rank follows from the rotation tests for nonendpoints
and the algebraic coordinate realization of the exterior pairing. -/
theorem second_independent (C : ExteriorCoordinates E)
    (A : Selection (matrixOne J (D.diff ∘ D.v)))
    (B : Selection (matrixTwo J D.v E.pair)) (rot : T → Test V ℂ 0)
    (hz : ∀ t x, EndpointArgument x → symbol (-D.v (1 - x)) (D.v x) (rot t) = 0)
    (hr : LinearIndependent ℂ (fun i : RegularSecond J =>
      fun t => regularSymbol D.v i.val.val (rot t))) :
    LinearIndependent ℂ (fun i : Grade (selectedWeight A B) 2 =>
      fun t : Test V ℂ 0 => regularSymbol D.v (selected A B i.val).val t) := by
  let e := Equiv.ofBijective _ (secondLabels_bijective A B)
  rw [← linearIndependent_equiv e]
  let F := (LinearMap.funLeft ℂ ℂ rot).prod (LinearMap.id (R := ℂ) (M := Test V ℂ 0 → ℂ))
  apply LinearIndependent.of_comp F
  apply independent_pair
  · exact hr
  · exact C.independent B
  · intro j
    funext t
    exact regularSymbol_zero_of_abelian (hz t) (B.pick j)

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
