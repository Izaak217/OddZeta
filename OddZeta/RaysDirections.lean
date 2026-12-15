module

import Batteries.Tactic.Lint
public import OddZeta.RaysCover
public import OddZeta.GraphSieveSpan
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysDirections · v0.3.1

Short generators of the full rectangular divisibility lattice.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Filter Finset Curve Topology


open Asym Real


variable {ι : Type} [Fintype ι] {α h : ι → ℝ} {D W L : ℕ} {P : ι → ℕ} {a X u : ℝ}
    {r : Option ι → ℝ}

/-- The saturation of a square integer matrix doubles the number of
directions and costs at most one factor of the dimension. -/
def room (ι : Type) [Fintype ι] := Fintype.card (Option ι) * Fintype.card (Directions ι)

/-- There are always enough directions to include the common index. -/
theorem room_pos (ι : Type) [Fintype ι] : 0 < room ι :=
  Nat.mul_pos Fintype.card_pos Fintype.card_pos

/-- An integer family generating every prescribed integral axis. -/
def Generates [DecidableEq ι] (A : Directions ι → Option ι → ℤ) (d : Option ι → ℕ) : Prop :=
  ∀ i, ∃ c : Directions ι → ℤ, ∀ l, ∑ j, c j * A j l = if l = i then (d i:ℤ) else 0

/-- Real linear combinations commute with taking the index and error forms. -/
theorem linear_combination (α : ι → ℝ) (B : Option ι → ℤ) (v : Option ι → ℝ)
    (x : Option ι → Option ι → ℤ) (he : ∀ l, (B l:ℝ) = ∑ j, v j * (x j l:ℝ))
    (l : Option ι) :
    linear α B l = ∑ j, v j * linear α (x j) l := by
  cases l with
  | none => exact he _
  | some i =>
    simp only [linear,Option.elim_some,he,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    ring

/-- A stronger cover of the doubled lattice also gives the unscaled cover. -/
theorem Covers.relax (hL : 0 < L) (hr : ∀ l, 0 < r l)
    (h : Covers α (2*D) (fun i => 2*P i) (room ι*L) r) : Covers α D P L r := by
  intro b
  obtain ⟨z,hd,hz⟩ := h b
  refine ⟨z,fun l => dvd_trans ?_ (hd l),fun l => (hz l).trans ?_⟩
  · cases l <;> simp
  · exact div_le_div_of_nonneg_left (hr l).le (by positivity)
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_left L (room_pos ι)))

variable [DecidableEq ι]

/-- Cover the parity translates, then saturate. The generators are short
in all linear forms and preserve each divisibility constraint. -/
theorem Covers.directions (hL : 0 < L)
    (h : Covers α (2*D) (fun i => 2*P i) (room ι*L) r) :
    ∃ A : Directions ι → Option ι → ℤ, Steps A α (fun l => l.elim D P) L r ∧
      Generates A (fun l => l.elim D P) := by
  let d := fun l : Option ι => l.elim D P
  let t := fun (j l : Option ι) => (d l:ℤ) * (if l = j then 1 else 0)
  choose z hz hab using (fun j => h (fun l => -linear α (t j) l))
  let x := fun j => z j + t j
  have hc (j l : Option ι) : x j l ≡ (d l:ℤ) * (if l = j then 1 else 0) [ZMOD (d l:ℤ)*2] := by
    change z j l + t j l ≡ t j l [ZMOD (d l:ℤ)*2]
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd,add_sub_cancel_right]
    have he : (d l:ℤ)*2 = (↑(l.elim (2*D) (fun i => 2*P i)):ℤ) := by
      cases l <;> simp [d,mul_comm]
    rw [he]
    exact hz j l
  have hx (j l : Option ι) : |linear α (x j) l| ≤ r l / ((room ι*L:ℕ):ℝ) := by
    simpa only [x,linear_add,sub_neg_eq_add] using hab j l
  obtain ⟨A,hs,hd,ha⟩ := scaled_saturation d hc
  refine ⟨A,⟨hd,?_⟩,hs⟩
  intro j l
  obtain ⟨v,hv,he⟩ := ha j
  rw [linear_combination α _ v x he]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Option ι, r l / ((room ι*L:ℕ):ℝ) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hv i)).trans (hx i l)
    _ = _ := by
      have hp := Fintype.card_pos (α := Option ι)
      have hξ := Fintype.card_pos (α := Directions ι)
      rw [sum_const,card_univ,nsmul_eq_mul,room]
      push_cast
      field_simp

end OddZeta.GraphSieve
end

#lint+ docBlameThm
