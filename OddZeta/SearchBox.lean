module

import Batteries.Tactic.Lint
public import OddZeta.SearchExecutable
public import OddZeta.SearchDigits
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchBox · v0.3.1

The corner data, prime band, least common multiple and rational candidate region of a closed integral box.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

/-- Closed rectangle in the order and the starting point. -/
structure Box where
  /-- Lower order. -/
  lo : ℕ
  /-- Upper order. -/
  hi : ℕ
  /-- Lower starting point. -/
  left : ℕ
  /-- Upper starting point. -/
  right : ℕ

namespace Box

/-- Both intervals are nonempty and positive. -/
def Valid (b : Box) : Prop :=
  0 < b.lo ∧ b.lo ≤ b.hi ∧ 0 < b.left ∧ b.left ≤ b.right

/-- Membership in the closed box, with no global region restriction. -/
def Inside (b : Box) (n N : ℕ) : Prop :=
  b.lo ≤ n ∧ n ≤ b.hi ∧ b.left ≤ N ∧ N ≤ b.right

/-- Decidability of box membership by four integer comparisons. -/
instance (b : Box) (n N : ℕ) : Decidable (b.Inside n N) := by
  unfold Inside
  infer_instance

/-- The number of steps between the lower and upper corners. -/
def span (b : Box) : ℕ := b.hi - b.lo + (b.right - b.left)

/-- All short intervals used in the common denominator. -/
def strips (b : Box) : Finset ℕ :=
  Ico b.left b.right ∪ Ioc b.lo b.hi ∪ Ioc (2*b.lo) (2*b.hi) ∪
    Ioc (b.lo+b.left) (b.hi+b.right)

/-- Exact least common multiple, with value one for the empty union. -/
def common (b : Box) : ℕ := b.strips.lcm id

/-- The manuscript's clearing factor. -/
def clearing (b : Box) : ℕ := 2^(b.span+1) * b.common^11

/-- Bound on a single multiplier and its derivative. -/
def large (b : Box) : ℕ := 13 * (b.hi+b.right)^2

/-- Common height bound for the first two cleared coefficients. -/
def height (b : Box) : ℕ := b.clearing * (1 + b.span * b.large * (1 + 4*b.span))

/-- The prime band of the box, with the central carry transition omitted. -/
def primes (b : Box) : Finset ℕ :=
  (Ioo (max b.hi b.right) (b.lo+b.left)).filter fun p =>
    Nat.Prime p ∧ p ∉ Icc (2*b.lo) (2*b.hi)

/-- The exact denominator condition together with the search region. -/
def admissible (b : Box) (n N : ℕ) : Bool :=
  decide (b.Inside n N ∧ n ≤ N ∧ N < 3*n) && below n N

/-- The final acceptance predicate tests precisely the required conditions. -/
theorem admissible_iff (b : Box) (n N : ℕ) :
    b.admissible n N = true ↔
      (b.Inside n N ∧ n ≤ N ∧ N < 3*n) ∧ (qmin n N:ℚ) ≤ limit n N := by
  simp only [admissible, Bool.and_eq_true, decide_eq_true_eq, below_iff]

/-- Explicit characterization of a chosen prime. -/
theorem mem_primes {b : Box} {p : ℕ} :
    p ∈ b.primes ↔ (b.hi < p ∧ b.right < p) ∧ p < b.lo+b.left ∧
      Nat.Prime p ∧ ¬(2*b.lo ≤ p ∧ p ≤ 2*b.hi) := by
  simp only [primes, mem_filter, mem_Ioo, max_lt_iff, mem_Icc, and_assoc]

/-- The modulus used in reconstruction is a product of primes. -/
theorem prime (b : Box) : ∀ p ∈ b.primes, Nat.Prime p :=
  fun _ hp => (mem_primes.mp hp).2.2.1

/-- All members of the four strips are positive. -/
theorem strips_pos {b : Box} (hb : b.Valid) {j : ℕ} (hj : j ∈ b.strips) : 0 < j := by
  simp only [strips, mem_union, mem_Ico, mem_Ioc] at hj
  unfold Valid at hb
  omega

/-- The exact lcm is positive. -/
theorem common_pos {b : Box} (hb : b.Valid) : 0 < b.common := by
  apply Nat.pos_of_ne_zero
  rw [common, Finset.lcm_ne_zero_iff]
  exact fun j hj => (strips_pos hb hj).ne'

/-- The clearing factor never vanishes on a valid box. -/
theorem clearing_pos {b : Box} (hb : b.Valid) : 0 < b.clearing := by
  have h := common_pos hb
  unfold clearing
  positivity

/-- The height is positive even for a singleton box. -/
theorem height_pos {b : Box} (hb : b.Valid) : 0 < b.height := by
  have h := clearing_pos hb
  unfold height
  positivity

/-- Each member of a strip divides the common factor. -/
theorem dvd_common {b : Box} {j : ℕ} (hj : j ∈ b.strips) : j ∣ b.common :=
  dvd_lcm hj

/-- The upper-sum strip contributes every denominator met along a forward path. -/
theorem sum_dvd {b : Box} {j : ℕ} (hl : b.lo+b.left < j) (hr : j ≤ b.hi+b.right) :
    j ∣ b.common := dvd_common (mem_union.mpr (.inr (mem_Ioc.mpr ⟨hl, hr⟩)))

/-- The doubled-order strip contributes the odd part of each order multiplier. -/
theorem double_dvd {b : Box} {j : ℕ} (hl : 2*b.lo < j) (hr : j ≤ 2*b.hi) :
    j ∣ b.common :=
  dvd_common (mem_union.mpr (.inl (mem_union.mpr (.inr (mem_Ioc.mpr ⟨hl,hr⟩)))))

/-- The left strip contributes the missing starting points. -/
theorem left_dvd {b : Box} {j : ℕ} (hl : b.left ≤ j) (hr : j < b.right) :
    j ∣ b.common :=
  dvd_common (mem_union.mpr (.inl (mem_union.mpr
    (.inl (mem_union.mpr (.inl (mem_Ico.mpr ⟨hl,hr⟩)))))))

end Box

end OddZeta.Search

#lint+ docBlameThm
