module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDirections
import Mathlib.Tactic.Ring

/-! # First-order ranks after selecting the normalized valuation columns · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open scoped Classical

/-- A finite family of functions with algebraic entries retains its row rank
when coefficients are extended to the complex numbers. The set of tests can be infinite. -/
theorem extend_column_rank {I P : Type} [Fintype I] {M : I → P → ℂ}
    (hM : ∀ i p, M i p ∈ AlgNumbers) (h : LinearIndependent AlgNumbers M) :
    LinearIndependent ℂ M := by
  let e := Algebra.linearMap AlgNumbers ℂ
  obtain ⟨L, hL⟩ := e.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot_of_injective (algebraMap AlgNumbers ℂ).injective)
  have h1 : L 1 = 1 := by
    have he := DFunLike.congr_fun hL (1 : AlgNumbers)
    simpa only [e, LinearMap.comp_apply, Algebra.linearMap_apply, map_one,
      LinearMap.id_apply] using he
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro c hc i
  by_contra hi
  let d := fun j => L ((c i)⁻¹ * c j)
  have hd : ∑ j, d j • M j = 0 := by
    funext p
    have hc' : (∑ j, c j * M j p) = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        using congrFun hc p
    have he (j) : d j • M j p = e (L ((c i)⁻¹ * (c j * M j p))) := by
      let a : AlgNumbers := ⟨M j p, hM j p⟩
      rw [← mul_assoc, mul_comm _ (M j p)]
      change e (d j) * e a = e (L (a • ((c i)⁻¹ * c j)))
      rw [map_smul, smul_eq_mul]
      exact mul_comm _ _
    simp only [Finset.sum_apply, Pi.smul_apply, he, ← map_sum, ← Finset.mul_sum, hc',
      mul_zero, map_zero, Pi.zero_apply]
  have hz := h d hd i
  rw [show d i = L ((c i)⁻¹ * c i) from rfl, inv_mul_cancel₀ hi, h1] at hz
  exact one_ne_zero hz

variable {V P U W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {J : Finset Index} {D : Places V P} {E : D.Exterior W}

/-- At a selected first-order endpoint the observed Kummer class is the normalized
valuation column, including the scale and sign in (4). -/
theorem firstClass_matrixOne (D : Places V P) (i : lowPart J 1) :
    i.val.firstClass (D.diff ∘ D.v) = matrixOne J (D.diff ∘ D.v) i := by
  have hi : i.val.Low 1 := (Finset.mem_filter.mp i.property).2
  rw [Index.firstClass, i.val.sample_low hi (by decide)]
  exact endpointSymbol_one D.bracket_diff i.val.hp.one_lt (D.diff_prime _ i.val.hp)
    i.val.h i.val.χ

/-- Every normalized valuation column is algebraic even though its defining ambient
class space is complex. -/
theorem matrixOne_algebraic (D : Places V P) (i : lowPart J 1) (p : P) :
    matrixOne J (D.diff ∘ D.v) i p ∈ AlgNumbers := by
  have hi : i.val.Low 1 := (Finset.mem_filter.mp i.property).2
  rw [← firstClass_matrixOne, Index.firstClass, i.val.sample_low hi (by decide),
    ← i.val.evaluate_eq, Index.evaluate, Finset.sum_apply]
  apply sum_mem
  intro b _
  rw [Pi.smul_apply, Pi.neg_apply]
  have hb := D.arguments (i.val.argument_mem b)
  exact mul_mem (i.val.weight 1 b).property
    (neg_mem (sub_mem (D.algebraic hb p) (D.algebraic hb (D.ref (D.below p)))))

/-- A quotient killing abelian classes annihilates the first component at each endpoint. -/
theorem firstClass_abelian_zero {u : ℂ → U}
    (hu : ∀ x, EndpointArgument x → u (1 - x) = 0) (i : lowPart J 1) :
    i.val.firstClass u = 0 := by
  have hi : i.val.Low 1 := (Finset.mem_filter.mp i.property).2
  rw [Index.firstClass, i.val.sample_low hi (by decide), ← i.val.evaluate_eq, Index.evaluate]
  apply Finset.sum_eq_zero
  intro b _
  rw [hu _ (i.val.argument_mem b), neg_zero, smul_zero]

/-- First-order directions split into a quotient detecting nonendpoints and the
normalized valuation differences detecting the remaining endpoint columns. -/
def firstDirections (D : Places V P) (u : ℂ → U) (i : Index) : U × (P → ℂ) :=
  (i.firstClass u, i.firstClass (D.diff ∘ D.v))

/-- Triangular combination of two independent lists. The first components of the
second list vanish, and the second components of the first list are unrestricted. -/
theorem independent_pair {I T : Type} [Fintype I] [Fintype T]
    (x : I ⊕ T → U × W)
    (hl : LinearIndependent ℂ (fun i : I => (x (.inl i)).1))
    (hr : LinearIndependent ℂ (fun j : T => (x (.inr j)).2))
    (hz : ∀ j : T, (x (.inr j)).1 = 0) :
    LinearIndependent ℂ x := by
  rw [Fintype.linearIndependent_iff] at hl hr ⊢
  intro c hc
  rw [Fintype.sum_sum_type] at hc
  have h₁ : ∀ i, c (.inl i) = 0 := by
    refine hl (fun i => c (.inl i)) ?_
    have he := congrArg (LinearMap.fst ℂ U W) hc
    simpa only [map_add, map_sum, map_smul, LinearMap.fst_apply, hz, smul_zero,
      Finset.sum_const_zero, add_zero, map_zero] using he
  have h₂ : ∀ i, c (.inr i) = 0 := by
    refine hr (fun i => c (.inr i)) ?_
    have he := congrArg (LinearMap.snd ℂ U W) hc
    simpa only [map_add, map_sum, map_smul, LinearMap.snd_apply, h₁, zero_smul,
      Finset.sum_const_zero, zero_add, map_zero] using he
  exact Sum.rec h₁ h₂

/-- The regular first-order positions. These are precisely the selected nonendpoints
of weight one. -/
abbrev RegularFirst (J : Finset Index) := {j : regularPart J // j.val.k = 1}

/-- The first positions are a disjoint union of the regular first-order list and the
chosen basis in the normalized valuation matrix. -/
def firstLabels (A : Selection (matrixOne J (D.diff ∘ D.v)))
    (B : Selection (matrixTwo J D.v E.pair)) :
    RegularFirst J ⊕ Fin (columnRank (matrixOne J (D.diff ∘ D.v))) →
      First (selectedWeight A B) :=
  Sum.elim (fun i => ⟨.inl i.val, by
    change ¬2 ≤ i.val.val.k
    rw [i.property]
    decide⟩) (fun j => ⟨.inr (.inl j), by
    have h : (A.pick j).val.Low 1 := (Finset.mem_filter.mp (A.pick j).property).2
    change ¬2 ≤ (A.pick j).val.k
    rw [h.2]
    decide⟩)

/-- This partition has neither repeated nor missing positions. -/
theorem firstLabels_bijective (A : Selection (matrixOne J (D.diff ∘ D.v)))
    (B : Selection (matrixTwo J D.v E.pair)) :
    Function.Bijective (firstLabels A B) := by
  constructor
  · rintro (i | j) (i' | j') h
    · have he : Sum.inl i.val = (Sum.inl i'.val : Labels J D E) :=
        congrArg (fun t : First (selectedWeight A B) => t.val) h
      exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj he))
    · have he : Sum.inl i.val = (Sum.inr (.inl j') : Labels J D E) :=
        congrArg (fun t : First (selectedWeight A B) => t.val) h
      contradiction
    · have he : Sum.inr (.inl j) = (Sum.inl i'.val : Labels J D E) :=
        congrArg (fun t : First (selectedWeight A B) => t.val) h
      contradiction
    · have he : Sum.inr (.inl j) = (Sum.inr (.inl j') : Labels J D E) :=
        congrArg (fun t : First (selectedWeight A B) => t.val) h
      exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj he))
  · rintro ⟨i | j | k, h⟩
    · exact ⟨.inl ⟨i, first_weight A B ⟨.inl i, h⟩⟩, rfl⟩
    · exact ⟨.inr j, rfl⟩
    · have ht : (B.pick k).val.Low 2 := (Finset.mem_filter.mp (B.pick k).property).2
      exact (h ht.2.ge).elim

/-- Independent nonendpoint Kummer classes and the chosen valuation basis give the
entire first rank. There is no separate assumption about independence at endpoints. -/
theorem firstDirections_independent (A : Selection (matrixOne J (D.diff ∘ D.v)))
    (B : Selection (matrixTwo J D.v E.pair)) {u : ℂ → U}
    (hu : ∀ x, EndpointArgument x → u (1 - x) = 0)
    (hr : LinearIndependent ℂ (fun i : RegularFirst J => i.val.val.firstClass u)) :
    LinearIndependent ℂ (fun t : First (selectedWeight A B) =>
      firstDirections D u (selected A B t.val).val) := by
  let e := Equiv.ofBijective _ (firstLabels_bijective A B)
  rw [← linearIndependent_equiv e]
  apply independent_pair
  · exact hr
  · change LinearIndependent ℂ (fun j => (A.pick j).val.firstClass (D.diff ∘ D.v))
    simp only [firstClass_matrixOne]
    exact extend_column_rank (fun j => matrixOne_algebraic D (A.pick j)) A.independent
  · exact fun j => firstClass_abelian_zero hu (A.pick j)

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
