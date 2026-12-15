module

import Batteries.Tactic.Lint
public import OddZeta.UnitCycle
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.UnitAverage · v0.3.1

A distribution almost invariant under each generator has small discrepancy
on every simultaneous congruence class, with no loss in the index.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve.Units

open Finset Filter
open scoped Topology

variable {R : Type} [AddCommGroup R] [Fintype R] {α ξ : Type}

/-- Total mass of the unnormalised indicator is the subgroup size. -/
theorem mark_total (H : AddSubgroup R) :
    ∑ x : R, mark H x = (Nat.card H:ℝ) := by
  classical
  rw [Nat.card_eq_fintype_card]
  unfold mark
  rw [sum_boole]
  exact congrArg Nat.cast (Fintype.card_subtype (fun x : R => x ∈ H)).symm

/-- The ratio of subgroup sizes is the length of the new cycle. -/
theorem card_step (H : AddSubgroup R) (v : R) :
    (Nat.card (H ⊔ AddSubgroup.zmultiples v : AddSubgroup R) : ℝ) =
      (Nat.card H:ℝ) * period H v := by
  classical
  have ht : ∑ x : R, (potential H v (x+v) - potential H v x) = 0 := by
    rw [sum_sub_distrib, show (∑ x : R, potential H v (x+v)) = ∑ x : R, potential H v x from
      Equiv.sum_comp (Equiv.addRight v) (potential H v),sub_self]
  simp_rw [potential_step] at ht
  rw [sum_sub_distrib,mark_total,← sum_div,mark_total,sub_eq_zero] at ht
  exact ((eq_div_iff (Nat.cast_pos.mpr (period_pos H v) : (0:ℝ) < _).ne').mp ht).symm

/-- The uniform measure on a subgroup, evaluated at a point. -/
def normal (H : AddSubgroup R) (x : R) : ℝ := mark H x / Nat.card H

/-- Translation discrepancy against all tests bounded between zero and one. -/
def Stable (U : Finset α) (φ : α → R) (v : R) (E : ℝ) : Prop :=
  ∀ f : R → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
    |(∑ x ∈ U, f (φ x + v)) - (∑ x ∈ U, f (φ x))| ≤ E

variable {U : Finset α} {φ : α → R} {E : ℝ} {v : R}

/-- A subgroup can be enlarged along one generator at cost at most E. -/
theorem change (H : AddSubgroup R) (hs : Stable U φ v E) :
    |(∑ x ∈ U, normal H (φ x)) -
      (∑ x ∈ U, normal (H ⊔ AddSubgroup.zmultiples v) (φ x))| ≤ E := by
  have h := hs (potential H v) (potential_bounds H v)
  rw [← sum_sub_distrib] at h ⊢
  have hpos : (1:ℝ) ≤ Nat.card H := by exact_mod_cast Nat.card_pos (α := H)
  have ht (x) : normal H (φ x) - normal (H ⊔ AddSubgroup.zmultiples v) (φ x) =
      (potential H v (φ x+v) - potential H v (φ x)) / Nat.card H := by
    rw [potential_step,normal,normal,card_step,sub_div,div_div, mul_comm (period H v:ℝ)]
  simp_rw [ht]
  rw [← sum_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (Nat.card H) : (0:ℝ) ≤ _)]
  exact (div_le_self (abs_nonneg _) hpos).trans h

/-- Successively average over generators. Each generator costs just one
test, even if its order in the next quotient is very large. -/
theorem extend (v : ξ → R) (J : Finset ξ) (hs : ∀ j ∈ J, Stable U φ (v j) E) :
    ∃ H : AddSubgroup R, (∀ j ∈ J, v j ∈ H) ∧
      |(∑ x ∈ U, mark ⊥ (φ x)) - ∑ x ∈ U, normal H (φ x)| ≤ (J.card:ℝ) * E := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨⊥,by simp,?_⟩
    simp [normal]
  | @insert j J hj ih =>
    obtain ⟨H,hh,hb⟩ := ih (fun i hi => hs i (mem_insert_of_mem hi))
    refine ⟨H ⊔ AddSubgroup.zmultiples (v j), ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact AddSubgroup.mem_sup.mpr ⟨0,H.zero_mem,_,AddSubgroup.mem_zmultiples _,zero_add _⟩
      · exact AddSubgroup.mem_sup.mpr ⟨_,hh i hi,0,AddSubgroup.zero_mem _,add_zero _⟩
    · rw [card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (abs_sub_le _ _ _).trans (add_le_add hb (change H (hs j (mem_insert_self _ _))))

/-- Quantitative equidistribution at zero for an arbitrary finite abelian group. -/
theorem at_zero [Fintype ξ] (v : ξ → R) (hs : ∀ j, Stable U φ (v j) E)
    (hg : ∀ H : AddSubgroup R, (∀ j, v j ∈ H) → ∀ y, y ∈ H) :
    |(∑ x ∈ U, mark ⊥ (φ x)) - (U.card:ℝ) / Fintype.card R| ≤ (Fintype.card ξ:ℝ)*E := by
  classical
  obtain ⟨H,hh,h⟩ := extend v univ (fun j _ => hs j)
  have he : H = ⊤ := top_unique fun y _ => hg H (fun j => hh j (mem_univ _)) y
  rw [he,card_univ] at h
  have ht : Nat.card (⊤ : AddSubgroup R) = Fintype.card R := by
    rw [← Nat.card_eq_fintype_card]
    exact (AddSubgroup.card_eq_iff_eq_top _).mpr rfl
  simpa [normal,mark,ht,div_eq_mul_inv] using h

end OddZeta.GraphSieve.Units
end

#lint+ docBlameThm
