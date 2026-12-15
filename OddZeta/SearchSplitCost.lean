module

import Batteries.Tactic.Lint
public import OddZeta.SearchSplitTree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchSplitCost · v0.3.1

Complete row tree, with bounds on the sum of stored bit lengths at each physical level.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

namespace Split

/-- The harmonic subtree and order-zero kernel, immediately below the root. -/
def head (u : ℕ) : Node := join (product harmonic (u-1)) (start u)

/-- Complete level accounting. Depth zero is the final matrix. Depth one
has the completed harmonic initialization and the order product. Below
that the two balanced trees have starting depths differing by one. -/
def level (u n : ℕ) : ℕ → ℕ
  | 0 => size (evaluate u n)
  | 1 => size (head u) + size (product (fun j => leaf j u) n)
  | t+2 =>
    layer harmonic (E (u-1)) 0 (u-1) t + (if t = 0 then size (start u) else 0) +
      layer (fun j => leaf j u) (E n) 0 n (t+1)

/-- Number of leaves, counting a single identity for an empty product. -/
def count (u n : ℕ) : ℕ := max 1 (u-1) + 1 + max 1 n

/-- Aggregate payload at any one level of the complete integer product. -/
theorem volume {u n X : ℕ} (hu : 0 < u) (hN : u ≤ 6*X) (hn : n ≤ 2*X) (t : ℕ) :
    level u n t ≤ 11*((baseBits X+3)*count u n) := by
  have h₁ : Leaves harmonic 0 (u-1) (baseBits X) :=
    fun _ _ hj => harmonic_fits (by omega)
  have h₂ : Leaves (fun j => leaf j u) 0 n (baseBits X) :=
    fun _ _ hj => leaf_fits hu (by omega) hN
  have h₃ : Fits (start u) (budget (baseBits X) 1) := by
    rw [budget_one]
    exact start_fits hN
  have ha : Fits (product harmonic (u-1)) (budget (baseBits X) (max 1 (u-1))) :=
    tree_fits h₁ (Nat.le_pow_clog (by decide) _)
  have hb : Fits (product (fun j => leaf j u) n) (budget (baseBits X) (max 1 n)) :=
    tree_fits h₂ (Nat.le_pow_clog (by decide) _)
  have hc : Fits (head u) (budget (baseBits X) (max 1 (u-1)+1)) :=
    fits_add (by omega) (by decide) ha h₃
  cases t with
  | zero =>
    exact size_budget (by unfold count; omega) (fits_add (by omega) (by omega) hc hb)
  | succ t =>
    cases t with
    | zero =>
      rw [level,count,mul_add (baseBits X+3) _ (max 1 n),mul_add]
      exact Nat.add_le_add (size_budget (by omega) hc) (size_budget (by omega) hb)
    | succ t =>
      have h₄ : (if t = 0 then size (start u) else 0) ≤ 11*((baseBits X+3)*1) := by
        split
        · exact size_budget (by decide) h₃
        · exact Nat.zero_le _
      have hl := layer_bound (d := E (u-1)) h₁ (Nat.le_pow_clog (by decide) _) t
      have hr := layer_bound (d := E n) h₂ (Nat.le_pow_clog (by decide) _) (t+1)
      rw [level]
      refine (Nat.add_le_add (Nat.add_le_add hl h₄) hr).trans_eq ?_
      unfold count
      ring

/-- The work model's width constant k can be set to twelve for the
matrix data, covering every level, its denominator and all signed entries. -/
theorem level_bound {u n X : ℕ} (hu : 0 < u) (hN : u ≤ 6*X) (hn : n ≤ 2*X) (t : ℕ) :
    level u n t ≤ Work.rowWidth 12 X := by
  have hc : count u n ≤ 9*X := by unfold count; omega
  refine (volume hu hN hn t).trans ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)).trans ?_)
  unfold baseBits Work.rowWidth
  nlinarith

/-- Beyond the common splitting depth there are only two additional joins. -/
theorem level_zero {u n X : ℕ} (hN : u ≤ 6*X) (hn : n ≤ 2*X) {t : ℕ}
    (ht : Work.depth X + 2 < t) : level u n t = 0 := by
  have hh : E (u-1) ≤ Work.depth X := Nat.clog_mono_right 2 (by omega)
  have h := (show E n ≤ Work.depth X from Nat.clog_mono_right 2 (by omega))
  obtain ⟨t,rfl⟩ : ∃ k, t = k+2 := ⟨t-2,by omega⟩
  rw [level,layer_zero _ (E (u-1)) _ _ t (by omega),
    layer_zero _ (E n) _ _ (t+1) (by omega),ite_eq_right (by omega)]

/-- The depth-independent bound also applies to the fully evaluated root. -/
theorem root_bound {u n X : ℕ} (hu : 0 < u) (hN : u ≤ 6*X) (hn : n ≤ 2*X) :
    size (evaluate u n) ≤ Work.rowWidth 12 X := level_bound hu hN hn 0

end Split

end OddZeta.Search

#lint+ docBlameThm
