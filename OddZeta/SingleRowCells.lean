module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.WitnessCenter
public import OddZeta.Residues

/-! # OddZeta.SingleRowCells · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

/-- The numerator indices of the common-carry intervals for B=A+1.
The lower endpoint is the ceiling of B/2. -/
def digits (A : ℕ) : Finset ℕ := Icc ((A+2)/2) A

/-- The two integer inequalities that characterize one carry cell. -/
def InCell (A p r i : ℕ) : Prop := A*r < i*p ∧ i*p ≤ (A+1)*r

/-- The simultaneous-carry condition is exactly the union of the selected
cells, with no loss at endpoints. -/
theorem carry_iff_cell {A p r : ℕ} (hA : 0 < A) (hr : r < p) :
    p ≤ 2*r ∧ p ≤ r+(A*r)%p ↔ ∃ i ∈ digits A, InCell A p r i := by
  have hp : 0 < p := by omega
  have he := Nat.div_add_mod (A*r) p
  constructor
  · rintro ⟨hc,hd⟩
    let i := A*r/p + 1
    have hi : i*p = p*(A*r/p) + p := by unfold i; ring
    have hlow : A*r < i*p := by
      have hm := Nat.mod_lt (A*r) hp
      omega
    have hhigh : i*p ≤ (A+1)*r := by rw [Nat.succ_mul A r]; omega
    refine ⟨i,mem_Icc.mpr ⟨?_,?_⟩,hlow,hhigh⟩
    · by_contra! ht
      have h1 := Nat.mul_le_mul_right p (show 2*i ≤ A by omega)
      have h2 := Nat.mul_le_mul_left A hc
      nlinarith only [h1,h2,hlow]
    · have ht := Nat.mul_lt_mul_of_pos_left hr hA
      exact (Nat.div_lt_iff_lt_mul hp).mpr ht
  · rintro ⟨i,hi,hlow,hhigh⟩
    have hu := (mem_Icc.mp hi).1
    constructor
    · apply Nat.le_of_mul_le_mul_left _ (show 0 < A+1 by omega)
      have ht := Nat.mul_le_mul_right p (show A+1 ≤ 2*i by omega)
      nlinarith only [ht,hhigh]
    · have ha : A*r/p < i := (Nat.div_lt_iff_lt_mul hp).mpr hlow
      have hb := Nat.mul_le_mul_right p ha
      rw [Nat.succ_mul, mul_comm (A*r/p)] at hb
      rw [Nat.add_mul,one_mul] at hhigh
      omega

/-- Within one quotient cell the index i is unique. -/
theorem InCell.index {A p r i : ℕ} (hr : r < p) (h : InCell A p r i) :
    (A+1)*r/p = i := by
  have hp : 0 < p := by omega
  refine le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr ?_))
    ((Nat.le_div_iff_mul_le hp).mpr h.2)
  rw [Nat.succ_mul A r, Nat.succ_mul i p]
  have := h.1
  omega

/-- The coefficient of n in a prime endpoint, equal to 1/(m+i/a). -/
noncomputable def endpoint (a m i : ℕ) : ℝ := (a:ℝ) / ((a*m+i:ℕ):ℝ)

/-- An endpoint in the article's normalization. -/
theorem endpoint_eq {a i : ℕ} (ha : 0 < a) (hi : 0 < i) (m : ℕ) :
    endpoint a m i = 1 / ((m:ℝ) + i/a) := by
  rw [endpoint, Nat.cast_add, Nat.cast_mul]
  field_simp

/-- Increasing the grid parameter moves this prime endpoint to the right. -/
theorem endpoint_le {A i : ℕ} (hi : 0 < i) (m : ℕ) :
    endpoint A m i ≤ endpoint (A+1) m i := by
  rw [endpoint,endpoint,div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  linarith [show 0 ≤ (i:ℝ) by positivity]

/-- A cutoff of the prime set taken at its exact real-valued endpoint. -/
noncomputable def leftPrimes (a n m i : ℕ) : Finset ℕ :=
  (⌊endpoint a m i * n⌋₊).primesLE

/-- Convert the real-valued endpoint test back to integer arithmetic. -/
theorem mem_leftPrimes {a n m i p : ℕ} (hi : 0 < i) :
    p ∈ leftPrimes a n m i ↔ p.Prime ∧ (a*m+i)*p ≤ a*n := by
  rw [leftPrimes,Nat.mem_primesLE,endpoint,Nat.le_floor_iff (by positivity),
    div_mul_eq_mul_div, le_div_iff₀ (by positivity), and_comm, mul_comm (p:ℝ)]
  norm_cast

/-- Primes in the half-open reciprocal interval; the lower endpoint is
excluded and the upper endpoint included. -/
noncomputable def cell (A n : ℕ) (z : ℕ × ℕ) : Finset ℕ :=
  leftPrimes (A+1) n z.1 z.2 \ leftPrimes A n z.1 z.2

/-- Primes in a cell have the stated quotient and the exact residue cut. -/
theorem mem_cell {A n m i p : ℕ} (hA : 0 < A) (hi : i ∈ digits A) :
    p ∈ cell A n (m,i) ↔ p.Prime ∧ n/p = m ∧ InCell A p (n%p) i := by
  obtain ⟨hi1,hi2⟩ := mem_Icc.mp hi
  have hi' : 0 < i := by omega
  rw [cell,mem_sdiff,mem_leftPrimes hi',mem_leftPrimes hi']
  dsimp only
  constructor
  · rintro ⟨⟨hp,hg⟩,hx⟩
    have hl : A*n < (A*m+i)*p := lt_of_not_ge fun h => hx ⟨hp,h⟩
    have hq : n/p = m := by
      refine le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp.pos).mpr ?_))
        ((Nat.le_div_iff_mul_le hp.pos).mpr ?_)
      · apply Nat.lt_of_mul_lt_mul_left (a:=A)
        refine hl.trans_le ?_
        rw [← mul_assoc, Nat.mul_succ]
        exact Nat.mul_le_mul_right p (by omega)
      · apply Nat.le_of_mul_le_mul_left _ (show 0 < A+1 by omega)
        rw [← mul_assoc]
        exact (Nat.mul_le_mul_right p (Nat.le_add_right _ _)).trans hg
    have he := Nat.div_add_mod n p
    rw [hq] at he
    refine ⟨hp,hq,?_,?_⟩
    · nlinarith only [hl,congrArg (A * ·) he]
    · nlinarith only [hg,congrArg ((A+1) * ·) he]
  · rintro ⟨hp,hq,hl,hg⟩
    have he := Nat.div_add_mod n p
    rw [hq] at he
    refine ⟨⟨hp,?_⟩,fun h => ?_⟩
    · nlinarith only [hg,congrArg ((A+1) * ·) he]
    · nlinarith only [hl,congrArg (A * ·) he,h.2]

end OddZeta.SingleRow

#lint+ docBlameThm

