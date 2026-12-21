module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodColumns
public import Mathlib.Data.Fintype.Pi



/-! # Totality with arbitrarily many marked factors · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Period


open Elliptic Finset
variable {K I : Type} [Field K] [Fintype I] {A X : I → Type}

/-- A product of linear measurements with one independent row in each slot. -/
def productRow (v : ∀ i, A i → K) (a : ∀ i, A i) : K := ∏ i, v i (a i)

/-- At a single slot the entire measurement is linear. -/
def slotMap [DecidableEq I] (v : ∀ i, A i → K) (i : I) :
    (A i → K) →ₗ[K] ((∀ j, A j) → K) where
  toFun w := fun a => w (a i) * ∏ j ∈ univ.erase i, v j (a j)
  map_add' a b := by ext; simp only [Pi.add_apply, add_mul]
  map_smul' r a := by ext; simp [mul_assoc]

/-- The formula for substituting one functional in a tensor row. -/
theorem slotMap_eq [DecidableEq I] (v : ∀ i, A i → K) (i : I) (w : A i → K) :
    slotMap v i w = productRow (Function.update v i w) := by
  funext a
  simp only [productRow]
  rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
  change w (a i) * (∏ j ∈ univ.erase i, v j (a j)) = _
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]

/-- Totality in each slot allows arbitrary linear forms to replace all
the measurements, slot by slot, inside a given subspace. -/
theorem complete_rows (u : ∀ i, X i → A i → K)
    (hu : ∀ i, Submodule.span K (Set.range (u i)) = ⊤)
    (W : Submodule K ((∀ i, A i) → K))
    (hw : ∀ x : ∀ i, X i, productRow (fun i => u i (x i)) ∈ W)
    (v : ∀ i, A i → K) : productRow v ∈ W := by
  classical
  suffices h : ∀ S : Finset I, ∀ z : ∀ i, A i → K, (∀ i ∉ S, z i ∈ Set.range (u i)) →
      productRow z ∈ W by
    exact h univ v (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro z hz
    choose x hx using fun i => hz i (notMem_empty i)
    rw [← show (fun i => u i (x i)) = z from funext hx]
    exact hw x
  | @insert i S _ ih =>
    intro z hz
    have h : Submodule.span K (Set.range (u i)) ≤ W.comap (slotMap z i) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, slotMap_eq]
      refine ih _ fun j hj => ?_
      by_cases e : j = i
      · subst j
        rw [Function.update_self]
        exact Set.mem_range_self x
      · rw [Function.update_of_ne e]
        exact hz j (by simp [hj,e])
    have hi := h (show z i ∈ Submodule.span K (Set.range (u i)) by rw [hu]; trivial)
    rwa [Submodule.mem_comap, slotMap_eq, Function.update_eq_self] at hi

/-- Totality of the independent product of a finite family of rows.
This includes a family of size zero. -/
theorem product_total [∀ i, Fintype (A i)] (u : ∀ i, X i → A i → K)
    (hu : ∀ i, Submodule.span K (Set.range (u i)) = ⊤) :
    Submodule.span K (Set.range fun x : ∀ i, X i =>
      productRow (fun i => u i (x i))) = ⊤ := by
  classical
  let W := Submodule.span K (Set.range fun x : ∀ i, X i =>
      productRow (fun i => u i (x i)))
  have h : ∀ v : ∀ i, A i → K, productRow v ∈ W :=
    complete_rows u hu W (fun x => Submodule.subset_span (Set.mem_range_self x))
  apply top_unique
  intro v _
  have hv : v = ∑ a : ∀ i, A i, v a • productRow (fun i b => if a i = b then 1 else (0 : K)) := by
    funext b
    rw [Finset.sum_apply, Finset.sum_eq_single b]
    · simp [productRow]
    · intro a _ hne
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
      simp only [Pi.smul_apply, smul_eq_mul, productRow]
      rw [Finset.prod_eq_zero (mem_univ j) (by simp [hj]), mul_zero]
    · simp
  rw [hv]
  exact W.sum_mem fun a _ => W.smul_mem _ (h _)

end OddZeta.V3.Period

#lint+ docBlameThm
