module

import Batteries.Tactic.Lint
public import OddZeta.V3.WindowCount
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! # The eliminating row forced by any optimal decoder · v3.0.0

Drop one observation with nonzero coefficient. Treat its companions as
part of the base field. This avoids a separate assertion about freeness
of affine coordinates after the row operation.
-/

@[expose] public section

namespace OddZeta.V3.WindowField

open IntermediateField Polynomial Finset

variable {K L ι κ τ : Type} [Field K] [Field L] [Algebra K L]
variable [Fintype κ]

/-- The row nullspace is nontrivial as soon as there are more rows than columns. -/
theorem row_null [Fintype ι] (A : κ → ι → K) (h : Fintype.card ι < Fintype.card κ) :
    ∃ w : κ → K, (∀ i, ∑ j, w j * A j i = 0) ∧ ∃ j, w j ≠ 0 := by
  have hn : ¬LinearIndependent K A := fun hi => h.not_ge <| by
    simpa only [Module.finrank_pi] using hi.fintype_card_le_finrank
  obtain ⟨w, hw, hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  exact ⟨w, fun i => by simpa [sum_apply] using congrFun hw i, hi⟩

/-- One linear combination with a nonzero coefficient replaces that observation. -/
theorem replace_row (w : κ → K) (y : κ → L) (i : κ) (hi : w i ≠ 0) :
    adjoin K (Set.range y) ≤
    adjoin K (insert (∑ j, algebraMap K L (w j) * y j) (y '' {i}ᶜ)) := by
  classical
  let E := adjoin K (insert (∑ j, algebraMap K L (w j) * y j) (y '' {i}ᶜ))
  have he (j : κ) (hj : j ≠ i) : y j ∈ E :=
    subset_adjoin K _ (Set.mem_insert_of_mem _ ⟨j, hj, rfl⟩)
  rw [adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  by_cases h : j = i
  · subst j
    have ha : (∑ j, algebraMap K L (w j) * y j) ∈ E := subset_adjoin K _ (Set.mem_insert ..)
    have hb : (∑ j ∈ univ.erase i, algebraMap K L (w j) * y j) ∈ E :=
      E.sum_mem (fun j hj => E.mul_mem (E.algebraMap_mem _) (he j (mem_erase.mp hj).1))
    have hm := E.div_mem (E.sub_mem ha hb) (E.algebraMap_mem (w i))
    rw [← sum_erase_add _ _ (mem_univ i), add_sub_cancel_left,
        mul_div_cancel_left₀ _ (show algebraMap K L (w i) ≠ 0 by simpa using hi)] at hm
    exact hm
  · exact he j h

/-- Elimination at exact cardinality forces degree one on every nonzero
combination of the samples that is polynomial in the single parameter. -/
theorem row_degree [Fintype τ] {z : τ → L} (hz : AlgebraicIndependent K z)
    (hcard : Fintype.card τ = Fintype.card κ)
    (y : κ → L) (hr : ∀ i, z i ∈ adjoin K (Set.range y))
    {x : L} (hx : x ∈ adjoin K (Set.range y))
    (w : κ → K) (hi : ∃ i, w i ≠ 0) {p : K[X]}
    (hp : ∑ j, algebraMap K L (w j) * y j = aeval x p) : p.natDegree = 1 := by
  classical
  obtain ⟨i, hi⟩ := hi
  have he := replace_row w y i hi
  rw [hp] at he
  apply last_slot hz (T := y '' {i}ᶜ) _ (he hx) (fun j => he (hr j))
  refine lt_of_le_of_lt (Set.encard_image_le _ _) ?_
  have h : ({i}ᶜ : Set κ) ⊂ Set.univ :=
    ⟨Set.subset_univ _, fun ne => ne (Set.mem_univ i) (Set.mem_singleton i)⟩
  simpa [hcard] using ((Set.toFinite _).encard_lt_encard h)

/-- Linear observations with one polynomial channel in each sample. -/
noncomputable def observe [Fintype ι] (A : κ → ι → K) (P : κ → K[X]) (x : L) (t : ι → L)
    (j : κ) : L := aeval x (P j) + ∑ i, algebraMap K L (A j i) * t i

/-- The affine part is cancelled as a polynomial identity at the parameter. -/
theorem observe_sum [Fintype ι] (A : κ → ι → K) (P : κ → K[X]) (x : L) (t : ι → L)
    (w : κ → K) (hw : ∀ i, ∑ j, w j * A j i = 0) :
    ∑ j, algebraMap K L (w j) * observe A P x t j = aeval x (∑ j, C (w j) * P j) := by
  simp only [observe, mul_add, sum_add_distrib, map_sum, map_mul, aeval_C]
  apply add_eq_left.mpr
  simp only [mul_sum, ← mul_assoc, ← map_mul]
  rw [sum_comm]
  exact sum_eq_zero fun i _ => by rw [← sum_mul, ← map_sum, hw, map_zero, zero_mul]

/-- At the exact number of targets a rational decoder forces a linear decoder
of the parameter. Constant terms can be removed before applying this result. -/
theorem eliminate [Fintype ι] [Fintype τ]
    (A : κ → ι → K) (P : κ → K[X]) (x : L) (t : ι → L)
    (hN : Fintype.card κ = Fintype.card ι + 1)
    (hP : ∀ j, (P j).coeff 0 = 0)
    {z : τ → L} (hz : AlgebraicIndependent K z)
    (hcard : Fintype.card τ = Fintype.card κ)
    (hr : ∀ i, z i ∈ adjoin K (Set.range (observe A P x t)))
    (hx : x ∈ adjoin K (Set.range (observe A P x t))) :
    ∃ w : κ → K, (∀ i, ∑ j, w j * A j i = 0) ∧ (∑ j, C (w j) * P j) = X := by
  obtain ⟨w, hw, hi⟩ := row_null A (by omega)
  let p := ∑ j, C (w j) * P j
  have hd : p.natDegree = 1 :=
    row_degree hz hcard _ hr hx w hi (observe_sum A P x t w hw)
  have hc : p.coeff 0 = 0 := by simp [p, hP]
  have he : p = C (p.coeff 1) * X := by
    simpa only [hc, map_zero, add_zero] using eq_X_add_C_of_natDegree_le_one hd.le
  have hn : p.coeff 1 ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul] at he
    simp [he] at hd
  refine ⟨fun j => (p.coeff 1)⁻¹ * w j, fun i => ?_, ?_⟩
  · rw [show ∑ j, (p.coeff 1)⁻¹ * w j * A j i =
        (p.coeff 1)⁻¹ * ∑ j, w j * A j i by rw [mul_sum]; simp only [mul_assoc],
        hw, mul_zero]
  · simp only [map_mul, mul_assoc, ← mul_sum]
    change C (p.coeff 1)⁻¹ * p = X
    conv => lhs; rhs; rw [he]
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]


/-- Even-step obstruction. If all samples lie in the field of one power and
fewer other generators than targets, the entire sequence cannot suffice. -/
theorem power_obstruction {δ : Type} {z : τ → L} (hz : AlgebraicIndependent K z)
    {T : Set L} (hT : T.encard < ENat.card τ) {x : L} (hx : x ∈ Set.range z)
    {s : ℕ} (hs : s ≠ 1) (y : δ → L)
    (hy : ∀ i, y i ∈ adjoin K (insert (x ^ s) T)) :
    ¬ ∀ i, z i ∈ adjoin K (Set.range y) := by
  intro hr
  have he : adjoin K (Set.range y) ≤ adjoin K (insert (x ^ s) T) :=
    adjoin_le_iff.mpr (Set.range_subset_iff.mpr hy)
  have h (i : τ) : z i ∈ adjoin K (insert (aeval x ((X : K[X]) ^ s)) T) := by
    simpa using he (hr i)
  obtain ⟨i, hi⟩ := hx
  have hu := last_slot hz hT (x := x) (p := X ^ s) (by rw [← hi] at h ⊢; exact h i) h
  exact hs (by simpa using hu)


end OddZeta.V3.WindowField

#lint+ docBlameThm
