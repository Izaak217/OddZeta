module

import Batteries.Tactic.Lint
public import OddZeta.SearchInverse
public import OddZeta.SearchTiles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchQueries · v0.3.1

Instrumented exact rational queries for both levels of the parity search.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

namespace Queries

/-- Search with a measured comparator. A zero cost is charged on an
empty or singleton interval, and a successful equality stops immediately. -/
def run (test : ℕ → Ordering × ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, l, _ => (l,0)
  | d+1, l, r =>
    if l < r then
      let m := (l+r)/2
      let q := test m
      let t := match q.1 with
        | .lt => run test d l (m-1)
        | .gt => run test d (m+1) r
        | .eq => (m,0)
      (t.1,q.2+t.2)
    else (l,0)

/-- Counting does not alter the returned index, even for an inconsistent
comparator. No assumption about a hidden solution enters the cost bound. -/
theorem run_spec {test : ℕ → Ordering × ℕ} {f : ℕ → Ordering} {B : ℕ}
    (ht : ∀ i, (test i).1 = f i ∧ (test i).2 ≤ B) (d l r : ℕ) :
    (run test d l r).1 = seek f d l r ∧ (run test d l r).2 ≤ d*B := by
  induction d generalizing l r with
  | zero => simp [run, seek]
  | succ d ih =>
    rw [run, seek, Nat.succ_mul]
    by_cases h : l < r
    · simp only [ite_eq_left h]
      obtain ⟨he,hc⟩ := ht ((l+r)/2)
      rw [he]
      cases f ((l+r)/2)
      · have ht' := ih l ((l+r)/2-1)
        exact ⟨ht'.1, (Nat.add_le_add hc ht'.2).trans_eq (add_comm _ _)⟩
      · exact ⟨rfl, (Nat.add_zero _).le.trans (hc.trans (Nat.le_add_left _ _))⟩
      · have ht' := ih ((l+r)/2+1) r
        exact ⟨ht'.1, (Nat.add_le_add hc ht'.2).trans_eq (add_comm _ _)⟩
    · simp [h]

/-- Instrument the adjacent-pair search. Each internal vertex evaluates
exactly one mass row at the middle start. -/
def pair (f : ℕ → ℚ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, l, _ => (l,0)
  | d+1, l, r =>
    if l+1 < r then
      let m := (l+r)/2
      let q := if f m ≤ 0 then pair f d m r else pair f d l m
      (q.1,q.2+1)
    else (l,0)

/-- The number of mass queries never exceeds the bracketing fuel. -/
theorem pair_spec (f : ℕ → ℚ) (d l r : ℕ) :
    (pair f d l r).1 = bracket f d l r ∧ (pair f d l r).2 ≤ d := by
  induction d generalizing l r with
  | zero => simp [pair, bracket]
  | succ d ih =>
    rw [pair, bracket]
    by_cases h : l+1 < r
    · simp only [ite_eq_left h]
      split
      · exact ⟨(ih _ _).1,Nat.succ_le_succ (ih _ _).2⟩
      · exact ⟨(ih _ _).1,Nat.succ_le_succ (ih _ _).2⟩
    · simp [h]

/-- One measured order test. Count the two endpoint rows, all internal
mass rows and both rows defining the final chord. -/
def order (x y : ℚ) (l r n : ℕ) : Ordering × ℕ :=
  if 0 < diffA x n l then (.lt,1)
  else if diffA x n r < 0 then (.gt,2)
  else if l = r then (.eq,2)
  else
    let q := pair (diffA x n) (E (r-l)) l r
    (sign (chord x y n q.1),q.2+4)

/-- One bracketing search and at most four other queries per order. -/
theorem order_spec (x y : ℚ) (l r n : ℕ) :
    (order x y l r n).1 = orderChoice x y l r n ∧
      (order x y l r n).2 ≤ E (r-l)+4 := by
  have h := pair_spec (diffA x n) (E (r-l)) l r
  simp only [order, orderChoice, adjacent, E] at *
  split
  · exact ⟨rfl,by dsimp; omega⟩
  split
  · exact ⟨rfl,by dsimp; omega⟩
  split
  · exact ⟨rfl,by dsimp; omega⟩
  simp only [h.1, true_and]
  exact Nat.add_le_add_right h.2 _

/-- Outer bisection depth for either parity. -/
def outer (b : Box) : ℕ := E (b.hi/2 - b.lo/2 + 1)

/-- Maximum depth for bracketing or final start bisection. -/
def inner (b : Box) : ℕ := E (b.right-1-(b.left-1)+1)

/-- Two nested searches followed by a final start search. -/
def trial (b : Box) (x y : ℚ) (s : ℕ) : (ℕ × ℕ) × ℕ :=
  let q := run (fun i => order x y (b.left-1) (b.right-1) (2*i+s))
    (outer b) (b.lo/2) (b.hi/2)
  let n := 2*q.1+s
  let t := run (fun j => (sign (-diffA x n j),1)) (inner b) (b.left-1) (b.right-1)
  ((n,t.1+1),q.2+t.2)

/-- Both the output and a uniform cost bound for one parity. -/
theorem trial_spec (b : Box) (x y : ℚ) (s : ℕ) :
    (trial b x y s).1 = b.trial x y s ∧
      (trial b x y s).2 ≤ outer b * (inner b+4) + inner b := by
  let f := fun i => order x y (b.left-1) (b.right-1) (2*i+s)
  let g := fun i => orderChoice x y (b.left-1) (b.right-1) (2*i+s)
  have ht : ∀ i, (f i).1 = g i ∧ (f i).2 ≤ inner b+4 := by
    intro i
    have h := order_spec x y (b.left-1) (b.right-1) (2*i+s)
    exact ⟨h.1,h.2.trans (Nat.add_le_add_right
      (Nat.clog_mono_right 2 (Nat.le_succ _)) _)⟩
  have hq := run_spec ht (outer b) (b.lo/2) (b.hi/2)
  let n := 2*(run f (outer b) (b.lo/2) (b.hi/2)).1+s
  have hn : n = b.seekOrder x y s := by
    unfold n
    rw [hq.1]; rfl
  have hh := run_spec (test := fun j => (sign (-diffA x n j),1))
    (f := fun j => sign (-diffA x n j)) (B := 1) (fun _ => ⟨rfl,le_rfl⟩)
    (inner b) (b.left-1) (b.right-1)
  rw [mul_one] at hh
  refine ⟨Prod.ext hn ?_,Nat.add_le_add hq.2 hh.2⟩
  exact (congrArg (fun m => m+1) hh.1).trans (by rw [hn]; rfl)

end Queries

end OddZeta.Search

#lint+ docBlameThm
