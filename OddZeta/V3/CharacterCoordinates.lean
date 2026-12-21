module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterHalfRank
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Both directions of the numerical coordinate change · v3.0.0

The inverse rows give the unprojected circular values, including the
rational Bernoulli correction. In the other direction a primitive value
is twice the signed half sum divided by its actual Gauss and Euler
multiplier. Both generated fields with the Tate coordinate are equal,
independently of the geometric inputs to algebraic independence.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Distribution

open HurwitzZeta Finset
open scoped Classical

variable {m w : ℕ} [NeZero m]

/-- Opposite terms in a surviving Fourier coefficient agree exactly. -/
theorem opposite_term (χ : Band m w) (a : (ZMod m)ˣ) :
    χ.val⁻¹ (-a.val) * projected w (-a.val) = χ.val⁻¹ a * projected w a.val := by
  have he : χ.val⁻¹ (-1) * (-1 : ℂ) ^ (w-1) = 1 := by
    refine (congrArg (χ.val⁻¹ (-1) * ·) χ.property.symm).trans ?_
    rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply (isUnit_one.neg)]
  have hs : projected w (-a.val) = (-1 : ℂ) ^ (w-1) * projected w a.val := by
    have h : ((-1 : ℂ)^(w-1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    rw [projected, projected, neg_neg]
    linear_combination -expZeta (ZMod.toAddCircle (-a.val)) w / 2 * h
  rw [hs, ← neg_one_mul a.val, map_mul, mul_mul_mul_comm, he, one_mul]

/-- Exact half-sum formula before restoring the Bernoulli term. -/
theorem half_sum (hm : (-1 : ZMod m) ≠ 1) (χ : Band m w) :
    2 * ∑ a : Half m, χ.val⁻¹ (rep a) * projected w (rep a).val = response χ.val w := by
  let e := Equiv.ofBijective _ ⟨signed_injective, signed_surjective hm⟩
  have h := parity_match χ.property 1
  simp only [Units.val_one, one_mul, map_one] at h
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool] at h
  have hn (a : Half m) : χ.val⁻¹ (e (true,a)) * projected w (e (true,a)).val =
      χ.val⁻¹ (rep a) * projected w (rep a).val := opposite_term χ (rep a)
  simp_rw [hn] at h
  rw [two_mul]
  exact h

/-- Explicit recovery of every primitive value from the original,
unprojected circular representatives and the Tate coordinate. -/
theorem value_from_half (hm : (-1 : ZMod m) ≠ 1) (hw : 1 < w) (χ : Band m w) :
    (index hw χ).value =
      (2 * ∑ a : Half m, χ.val⁻¹ (rep a) *
        (expZeta (ZMod.toAddCircle (rep a).val) w -
          (tateCorrection w (rep a).val : ℂ) * tau ^ w)) / (scalar χ : ℂ) := by
  simp_rw [unproject _ hw, add_sub_cancel_right]
  rw [half_sum hm χ, response_eq hw, mul_div_cancel_left₀]
  exact fun h => scalar_ne hw χ (Subtype.ext h)

/-- A coefficient field containing the Tate coordinate contains one
complete list if and only if it contains the other one. -/
theorem coordinates_mem_iff (R : IntermediateField AlgNumbers ℂ) (h : tau ∈ R)
    (hm : (-1 : ZMod m) ≠ 1) (hw : 1 < w) :
    (∀ χ : Band m w, (index hw χ).value ∈ R) ↔
      (∀ a : Half m, expZeta (ZMod.toAddCircle (rep a).val) w ∈ R) := by
  constructor
  · intro he a
    rw [unprojected_eq R h _ hw]
    refine R.add_mem (Subtype.property _) (R.sum_mem fun χ _ => ?_)
    rw [Algebra.smul_def]
    exact R.mul_mem (Subtype.property _) (he χ)
  · intro he χ
    rw [value_from_half hm hw χ]
    refine R.div_mem (R.mul_mem (by norm_num) (R.sum_mem fun a _ => ?_)) (R.algebraMap_mem (scalar χ))
    refine R.mul_mem (R.algebraMap_mem (⟨_, char_mem χ.val⁻¹ (rep a)⟩ : AlgNumbers)) ?_
    exact R.sub_mem (he a) (R.mul_mem (SubfieldClass.ratCast_mem R _) (R.pow_mem h w))

/-- Equality of generated fields in the presence of any further fixed
coordinates, in particular the complete set of first-degree coordinates. -/
theorem generated_eq (T : Set ℂ) (ht : tau ∈ IntermediateField.adjoin AlgNumbers T)
    (hm : (-1 : ZMod m) ≠ 1) (hw : 1 < w) :
    IntermediateField.adjoin AlgNumbers
      (T ∪ Set.range fun χ : Band m w => (index hw χ).value) =
    IntermediateField.adjoin AlgNumbers
      (T ∪ Set.range fun a : Half m => expZeta (ZMod.toAddCircle (rep a).val) w) := by
  have ht' (U : Set ℂ) : tau ∈ IntermediateField.adjoin AlgNumbers (T ∪ U) :=
    IntermediateField.adjoin.mono _ _ _ Set.subset_union_left ht
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    refine Set.union_subset (fun _ hx => IntermediateField.subset_adjoin _ _ (.inl hx)) ?_
    apply Set.range_subset_iff.mpr
    exact (coordinates_mem_iff _ (ht' _) hm hw).mpr fun a =>
      IntermediateField.subset_adjoin _ _ (.inr ⟨a,rfl⟩)
  · apply IntermediateField.adjoin_le_iff.mpr
    refine Set.union_subset (fun _ hx => IntermediateField.subset_adjoin _ _ (.inl hx)) ?_
    apply Set.range_subset_iff.mpr
    exact (coordinates_mem_iff _ (ht' _) hm hw).mp fun χ =>
      IntermediateField.subset_adjoin _ _ (.inr ⟨χ,rfl⟩)

/-- The same statement simultaneously at every higher weight. -/
theorem all_orders_eq (T : Set ℂ) (ht : tau ∈ IntermediateField.adjoin AlgNumbers T)
    (hm : (-1 : ZMod m) ≠ 1) :
    IntermediateField.adjoin AlgNumbers
      (T ∪ Set.range fun x : ListAt m => (toIndex x).value) =
    IntermediateField.adjoin AlgNumbers
      (T ∪ Set.range (circular (rep (m := m)))) := by
  have ht' (U : Set ℂ) : tau ∈ IntermediateField.adjoin AlgNumbers (T ∪ U) :=
    IntermediateField.adjoin.mono _ _ _ Set.subset_union_left ht
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    refine Set.union_subset (fun _ hx => IntermediateField.subset_adjoin _ _ (.inl hx)) ?_
    rintro _ ⟨⟨w,χ⟩,rfl⟩
    let U := Set.range (circular (rep (m := m)))
    refine (coordinates_mem_iff _ (ht' U) hm w.property).mpr (fun a => ?_) χ
    exact IntermediateField.subset_adjoin AlgNumbers (T ∪ U) (.inr ⟨(w,a),rfl⟩)
  · apply IntermediateField.adjoin_le_iff.mpr
    refine Set.union_subset (fun _ hx => IntermediateField.subset_adjoin _ _ (.inl hx)) ?_
    rintro _ ⟨⟨w,a⟩,rfl⟩
    let U := Set.range fun x : ListAt m => (toIndex x).value
    refine (coordinates_mem_iff _ (ht' U) hm w.property).mp (fun χ => ?_) a
    exact IntermediateField.subset_adjoin AlgNumbers (T ∪ U) (.inr ⟨⟨w,χ⟩,rfl⟩)

end OddZeta.V3.Character.Distribution

#lint+ docBlameThm

