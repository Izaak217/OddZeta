module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchRotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Separating a frequency by a finite product of linear operators · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset
open scoped Classical


namespace Rotation

variable {V I : Type} [AddCommGroup V] [Module ℂ V] [Fintype I]

/-- A relation stable under the selected rotation is annihilated, with the
correct scalar factor on each column. -/
theorem difference (x : I → V) (T : V →ₗ[ℂ] V) (a : I → ℂ)
    (ht : ∀ i, T (x i) = a i • x i) (c : I → ℂ) (b : ℂ)
    (h : T (∑ i, c i • x i) = b • (∑ i, c i • x i)) :
    (∑ i, (c i * (a i - b)) • x i) = 0 := by
  have he := sub_eq_zero.mpr h
  rw [map_sum, smul_sum, ← sum_sub_distrib] at he
  refine (sum_congr rfl fun i _ => ?_).trans he
  rw [map_smul, ht, mul_smul, sub_smul, smul_sub, smul_comm (c i) b]

/-- Apply a product of T - aⱼ to a relation without needing a simultaneous
diagonalization theorem or an invertible endomorphism. -/
theorem filter_zero (x : I → V) (T : V →ₗ[ℂ] V) (a : I → ℂ)
    (ht : ∀ i, T (x i) = a i • x i) (c : I → ℂ)
    (h : (∑ i, c i • x i) = 0) (s : Finset I) :
    (∑ i, (c i * ∏ j ∈ s, (a i - a j)) • x i) = 0 := by
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty, mul_one] using h
  | @insert u s hu ih =>
    have he := difference x T a ht (fun i => c i * ∏ j ∈ s, (a i - a j)) (a u)
      (by rw [ih, map_zero, smul_zero])
    refine (sum_congr rfl fun i _ => ?_).trans he
    rw [prod_insert hu, mul_comm (a i - a u), ← mul_assoc]

/-- Keep only the active eigenspace in a relation invariant under T. Independence
in this one fiber forces the chosen coefficient to be zero. -/
theorem coefficient (x : I → V) (T : V →ₗ[ℂ] V) (a : I → ℂ)
    (ht : ∀ i, T (x i) = a i • x i) (c : I → ℂ)
    (h : T (∑ i, c i • x i) = ∑ i, c i • x i)
    (i : I) (hi : a i ≠ 1)
    (hs : LinearIndependent ℂ (fun j : {j // a j = a i} => x j.val)) :
    c i = 0 := by
  let s := univ.filter (fun j => a j ≠ a i)
  let d := fun u => c u * (a u - 1) * ∏ j ∈ s, (a u - a j)
  have hd : (∑ u, d u • x u) = 0 :=
    filter_zero x T a ht _ (difference x T a ht c 1 (by rw [one_smul, h])) s
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j => a j = a i)] at hd
  have hz : (∑ u : {j // ¬a j = a i}, d u.val • x u.val) = 0 := by
    refine sum_eq_zero fun u _ => ?_
    have hu : u.val ∈ s := mem_filter.mpr ⟨mem_univ _, u.property⟩
    have ht : (∏ j ∈ s, (a u.val - a j)) = 0 := prod_eq_zero hu (sub_self _)
    rw [show d u.val = 0 by unfold d; rw [ht, mul_zero], zero_smul]
  rw [hz, add_zero] at hd
  have hu : d i = 0 :=
    Fintype.linearIndependent_iff.mp hs (fun j => d j.val) hd ⟨i, rfl⟩
  have hp : (∏ j ∈ s, (a i - a j)) ≠ 0 := prod_ne_zero_iff.mpr
    (fun _ hj => sub_ne_zero.mpr (Ne.symm (mem_filter.mp hj).2))
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hu).resolve_right hp)).resolve_right (sub_ne_zero.mpr hi)

end Rotation

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
