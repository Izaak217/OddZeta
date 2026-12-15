module

import Batteries.Tactic.Lint
public import OddZeta.SearchSplitSize
public import OddZeta.SearchCost
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchSplitTree · v0.3.1

Certified aggregate bit volumes at every depth of the balanced matrix evaluation.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

namespace Split

/-- Each signed integer has one sign bit and enough magnitude bits
including the case of an exact power of two. -/
def size (v : Node) : ℕ := E v.d + 1 +
  ∑ i ∈ range 5, (E (v.a i).natAbs + 2 + (E (v.b i).natAbs + 2))

/-- The eleven stored integers fit the specified aggregate bit volume. -/
theorem Fits.size {v : Node} {w : ℕ} (h : Fits v w) : Split.size v ≤ 11*(w+2) := by
  have hd : E v.d ≤ w := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    (by exact_mod_cast h.1)
  have ha : ∀ z : ℤ, |z| ≤ 2^w → E z.natAbs ≤ w := by
    intro z hz
    rw [E,Nat.clog_le_iff_le_pow (by decide)]
    rw [← Int.ofNat_le, Int.natCast_natAbs,Int.natCast_pow,Nat.cast_ofNat]
    exact hz
  have hs : ∀ i ∈ range 5,
      E (v.a i).natAbs + 2 + (E (v.b i).natAbs + 2) ≤ (w+2)+(w+2) := by
    intro i hi
    have ht := h.2 i (by rw [mem_range] at hi; omega)
    exact Nat.add_le_add (Nat.add_le_add_right (ha _ ht.1) _) (Nat.add_le_add_right (ha _ ht.2) _)
  unfold Split.size
  refine (Nat.add_le_add (Nat.add_le_add_right hd _) (sum_le_sum hs)).trans ?_
  rw [sum_const,smul_eq_mul,card_range]
  omega

/-- Magnitude budget for a segment counted in leaf units. -/
def budget (w n : ℕ) : ℕ := (w+3)*n - 3

/-- One leaf's budget. -/
theorem budget_one (w : ℕ) : budget w 1 = w := by simp [budget]

/-- Joining two nonempty segments spends at most three more bits than the
sum of their individual magnitude budgets. -/
theorem fits_add {v u : Node} {w a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hv : Fits v (budget w a)) (hu : Fits u (budget w b)) :
    Fits (join v u) (budget w (a+b)) := by
  have h₁ := Nat.le_mul_of_pos_right (w+3) ha
  have h₂ := Nat.le_mul_of_pos_right (w+3) hb
  apply (hv.join hu).mono
  rw [budget,budget,budget,mul_add]
  omega

/-- A bound on every leaf in a consecutive range of input indices. -/
def Leaves (f : ℕ → Node) (j n w : ℕ) : Prop :=
  ∀ i, j ≤ i → i < j+n → Fits (f i) w

/-- The left child uses the same leaf bounds. -/
theorem Leaves.left {f : ℕ → Node} {j n w : ℕ} (h : Leaves f j n w) :
    Leaves f j (n/2) w := fun i hi hi' => h i hi (by omega)

/-- The right child uses the same leaf bounds. -/
theorem Leaves.right {f : ℕ → Node} {j n w : ℕ} (h : Leaves f j n w) :
    Leaves f (j+n/2) (n-n/2) w := fun i hi hi' => h i (by omega) (by omega)

/-- Magnitude at a tip, with one unit of volume allowed for the empty product. -/
theorem tip_fits {f : ℕ → Node} {j n w : ℕ} (h : Leaves f j n w) (hn : n ≤ 1) :
    Fits (tip f j n) (budget w (max 1 n)) := by
  rw [max_eq_left hn,budget_one,tip]
  split
  · exact fits_unit _
  · exact h j le_rfl (by omega)

/-- Each matrix in the balanced product is bounded by its leaf count. -/
theorem tree_fits {f : ℕ → Node} {j n d w : ℕ} (h : Leaves f j n w)
    (hd : n ≤ 2^d) : Fits (tree f d j n) (budget w (max 1 n)) := by
  induction d generalizing j n with
  | zero => exact tip_fits h hd
  | succ d ih =>
    rw [pow_succ] at hd
    rw [tree]
    split
    next hn =>
      have hh := fits_add (show 0 < max 1 (n/2) by omega)
        (show 0 < max 1 (n-n/2) by omega) (ih h.left (by omega)) (ih h.right (by omega))
      rwa [show max 1 (n/2)+max 1 (n-n/2) = max 1 n by omega] at hh
    next hn => exact tip_fits h (by omega)

/-- Aggregate storage of all nodes at level t, measured from the root. -/
def layer (f : ℕ → Node) : ℕ → ℕ → ℕ → ℕ → ℕ
  | d,j,n,0 => size (tree f d j n)
  | 0,_,_,_+1 => 0
  | d+1,j,n,t+1 =>
    if 1 < n then layer f d j (n/2) t + layer f d (j+n/2) (n-n/2) t else 0

/-- There are no levels below the chosen depth. -/
theorem layer_zero (f : ℕ → Node) (d j n t : ℕ) (ht : d < t) :
    layer f d j n t = 0 := by
  induction t generalizing d j n with
  | zero => omega
  | succ t ih =>
    cases d with
    | zero => rfl
    | succ d => simp [layer,ih d _ _ (by omega)]

/-- From a magnitude bound to the total width of a node. -/
theorem size_budget {v : Node} {w n : ℕ} (hn : 0 < n) (h : Fits v (budget w n)) :
    size v ≤ 11*((w+3)*n) := by
  have hh := Nat.le_mul_of_pos_right (w+3) hn
  refine h.size.trans (Nat.mul_le_mul_left _ ?_)
  unfold budget
  omega

/-- The whole layer has the same linear-in-leaves size bound as the root.
The children partition the leaf range and charge no shared leaf twice. -/
theorem layer_bound {f : ℕ → Node} {j n d w : ℕ} (h : Leaves f j n w)
    (hd : n ≤ 2^d) (t : ℕ) : layer f d j n t ≤ 11*((w+3)*max 1 n) := by
  induction t generalizing d j n with
  | zero =>
    rw [layer]
    exact size_budget (by omega) (tree_fits h hd)
  | succ t ih =>
    cases d with
    | zero => exact Nat.zero_le _
    | succ d =>
      rw [layer]
      split
      next hn =>
        rw [pow_succ] at hd
        refine (Nat.add_le_add (ih h.left (by omega : n/2 ≤ 2^d))
          (ih h.right (by omega : n-n/2 ≤ 2^d))).trans_eq ?_
        rw [← mul_add,← mul_add,show max 1 (n/2)+max 1 (n-n/2) = max 1 n by omega]
      next => exact Nat.zero_le _

end Split

end OddZeta.Search

#lint+ docBlameThm
