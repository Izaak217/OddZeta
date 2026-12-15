module

import Batteries.Tactic.Lint
public import OddZeta.SearchWidths
public import OddZeta.SearchDyadic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchCost · v0.3.1

Conditional composition in a fast arithmetic model. No runtime claim about the reference evaluator is made.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

namespace Work

/-- A price for a fixed family of arithmetic tasks. The first argument
is an aggregate bit-width bound per level, and the second is the height
of the balanced tree, with zero denoting one level. The inequality is an
external algorithmic hypothesis for fast arithmetic and selected remainders. -/
structure Rates (A r : ℕ) where
  /-- Bit-operation price of the task. -/
  price : ℕ → ℕ → ℕ
  /-- An upper bound for all input sizes and heights, independent of X. -/
  fast : ∀ w h, price w h ≤ A*(h+1)*w*(E w+1)^r

/-- Width allowed for an exact row query, or for the fixed number of
rational operands attached to a tile. In an implementation the constant
k must cover the binary splitting matrices and auxiliary sums. -/
def rowWidth (k X : ℕ) : ℕ := 2^k*X*(E X+1)

/-- A balanced tree on at most 8 X leaves fits this height. -/
def depth (X : ℕ) : ℕ := E (8*X)

/-- The same depth covers the actual prime and lcm input lists. -/
theorem depth_inputs {X : ℕ} (hx : 0 < X) {z : ℕ × ℕ} (hz : z ∈ retained X) :
    E (cut X z).primes.card ≤ depth X ∧ E (cut X z).strips.card ≤ depth X :=
  ⟨Nat.clog_mono_right 2 (prime_count hz),
    Nat.clog_mono_right 2 ((card_le_card (Width.subset hx z)).trans_eq (card_range _))⟩

variable {A r : ℕ} (c : Rates A r)

/-- One sieve, the measured exact row budget, and one batch per retained
tile. The batch width includes the actual lcm and prime-list data. -/
def block (k X : ℕ) : ℕ :=
  c.price (8*X) (depth X) +
  (Queries.clipped X).2 * c.price (rowWidth k X) (depth X) +
  ∑ z ∈ retained X, c.price (rowWidth k X + Width.tileData X (cut X z)) (depth X)

/-- Constant in a single operation-family charge. -/
def factor (A r k : ℕ) : ℕ := 4*A*2^k*(k+2)^r

/-- The bit length of the width budget grows at most logarithmically
in X, with a fully explicit coefficient. -/
theorem log_width {k X w : ℕ} (hw : w ≤ rowWidth k X) :
    E w + 1 ≤ (k+2)*(E X+1) := by
  have h : X ≤ 2^E X := Nat.le_pow_clog (by decide) _
  have hl : E X+1 ≤ 2^E X := Nat.lt_two_pow_self
  have ht : E w ≤ k+E X+E X := by
    rw [E, Nat.clog_le_iff_le_pow (by decide),pow_add,pow_add]
    exact hw.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ h) hl)
  nlinarith

/-- One tree of the allowed depth and volume has the specified price. -/
theorem one {k X w : ℕ} (hw : w ≤ rowWidth k X) :
    c.price w (depth X) ≤ factor A r k * X * (E X+1)^(r+2) := by
  have hd : depth X+1 ≤ 4*(E X+1) := by
    have h : depth X ≤ E X+3 := Width.small (X := X) le_rfl
    omega
  refine (c.fast _ _).trans ?_
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left A hd) hw)
    (Nat.pow_le_pow_left (log_width hw) r)).trans_eq ?_
  rw [Nat.mul_pow,pow_add]
  unfold rowWidth factor
  ring

/-- Extra thirteen bits in the scale constant suffice to cover a tile's
arithmetic data as well as all the row inputs. -/
theorem augmented {X : ℕ} (hx : 0 < X) (k : ℕ) {z : ℕ × ℕ} (hz : z ∈ retained X) :
    rowWidth k X + Width.tileData X (cut X z) ≤ rowWidth (k+13) X := by
  refine (Nat.add_le_add_left (Width.tileData_bound hx hz) _).trans ?_
  have h : 2^k+4096 ≤ (2:ℕ)^(k+13) := by
    rw [pow_add]
    have hp : 0 < (2:ℕ)^k := by positivity
    norm_num
    omega
  unfold rowWidth
  rw [← add_mul,← add_mul]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)

/-- Explicit dyadic bit-price bound in the stated model. The power six
comes from the instrumented bisections and the actual number of boxes. -/
theorem block_bound (k : ℕ) {X : ℕ} (hx : 1 < X) :
    block c k X ≤ 481*factor A r (k+13)*X*(E X+1)^(r+8) := by
  let V := factor A r (k+13)*X*(E X+1)^(r+2)
  have hr : rowWidth k X ≤ rowWidth (k+13) X := by
    unfold rowWidth
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (by omega)))
  have hs : 8*X ≤ rowWidth (k+13) X := by
    have hp : (2:ℕ)^3 ≤ 2^(k+13) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.mul_le_mul_right X hp).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hb : (∑ z ∈ retained X,
      c.price (rowWidth k X + Width.tileData X (cut X z)) (depth X)) ≤
      (retained X).card*V := by
    refine (sum_le_sum (g := fun _ => V)
      (fun _ hz => one c (augmented (by omega) k hz))).trans_eq ?_
    rw [sum_const,smul_eq_mul]
  have hn : 1 + (Queries.clipped X).2 + (retained X).card ≤ 481*(E X+1)^6 := by
    have h := Queries.clipped_budget hx
    have h' := Queries.retained_card hx
    have h₁ : 1 ≤ (E X+1)^6 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h₂ : (E X)^4 ≤ (E X+1)^6 :=
      (Nat.pow_le_pow_left (Nat.le_succ _) 4).trans (Nat.pow_le_pow_right
        (Nat.succ_pos _) (by decide))
    have h₃ : (E X)^6 ≤ (E X+1)^6 := Nat.pow_le_pow_left (Nat.le_succ (E X)) 6
    omega
  refine (Nat.add_le_add (Nat.add_le_add (one c hs)
    (Nat.mul_le_mul_left _ (one c hr))) hb).trans ?_
  calc
    _ = (1+(Queries.clipped X).2+(retained X).card)*V := by unfold V; ring
    _ ≤ 481*(E X+1)^6*V := Nat.mul_le_mul_right _ hn
    _ = _ := by unfold V; rw [pow_add,pow_add]; ring

/-- The sum of the covered dyadic scales is at most twice the last one. -/
theorem dyadic_sum (t : ℕ) : (∑ d ∈ range t, 2^(d+1)) ≤ 2*2^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,pow_succ (2:ℕ) t]
    omega

/-- Process each whole dyadic block meeting the interval from two to Y.
An implementation may discard all outputs above Y. -/
def total (k Y : ℕ) : ℕ := ∑ d ∈ range (Nat.log 2 Y), block c k (2^(d+1))

/-- Quasi-linear composition of the certified denominator-list query counts
with the explicit arithmetic model, including the final partial block. -/
theorem total_bound (k : ℕ) {Y : ℕ} (hy : 0 < Y) :
    total c k Y ≤ 962*factor A r (k+13)*Y*(E Y+1)^(r+8) := by
  let W := 481*factor A r (k+13)*(E Y+1)^(r+8)
  have hp := Nat.pow_log_le_self 2 hy.ne'
  have ht : total c k Y ≤ ∑ d ∈ range (Nat.log 2 Y), W*2^(d+1) := by
    apply sum_le_sum
    intro d hd
    have hx : 1 < (2:ℕ)^(d+1) := one_lt_pow₀ (by decide) (by omega)
    have hl := (Nat.pow_le_pow_right (by decide : 0 < 2) (mem_range.mp hd)).trans hp
    have he := Nat.clog_mono_right 2 hl
    refine (block_bound c k hx).trans ?_
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right he 1) (r+8))).trans_eq ?_
    unfold W E
    ring
  rw [← mul_sum] at ht
  refine ht.trans ((Nat.mul_le_mul_left W ((dyadic_sum _).trans
    (Nat.mul_le_mul_left 2 hp))).trans_eq ?_)
  unfold W
  ring

end Work

end OddZeta.Search

#lint+ docBlameThm
