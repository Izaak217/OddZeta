module

import Batteries.Tactic.Lint
public import OddZeta.SearchList
public import OddZeta.SearchFastDigits
public import Init.Data.Nat.PowMod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchFastList · v0.3.1

An executable variant using modular powering and truncated prime-power corner data.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

open Filter

/-- The full shared part via one modular power and one gcd. -/
def sharedMod (D h : ℕ) : ℕ := D.gcd (Nat.powMod h (Nat.log 2 D+1) D)

/-- No factorization of the grid denominator is needed. -/
theorem sharedMod_eq (D h : ℕ) : sharedMod D h = shared D h := by
  rw [sharedMod, Nat.powMod_def, shared, Nat.gcd_comm D, (Nat.mod_modEq _ _).gcd_eq,
    Nat.gcd_comm]

/-- The fast arithmetic version of the correction list with the same anchor. -/
def correctionsMod (n N : ℕ) (m : ℤ) : Finset ℤ :=
  let D := Q n
  let w := D * row 4 n N
  let L := D / sharedMod D w.den
  candidates L (solve w.num w.den L) m

/-- The use of modular powers preserves the output for every integral anchor. -/
theorem correctionsMod_eq (n N : ℕ) (m : ℤ) :
    correctionsMod n N m = corrections n N m := by
  simp only [correctionsMod, sharedMod_eq, corrections, correct]

/-- Test the exact ceiling with no full powering of the row denominator. -/
def belowMod (n N : ℕ) : Bool :=
  let D := Q n
  let h := ((D:ℚ) * row 4 n N).den
  decide (((h * sharedMod D h : ℕ):ℚ) ≤ limit n N)

/-- The rational acceptance predicate is unchanged. -/
theorem belowMod_eq (n N : ℕ) : belowMod n N = below n N := by
  apply Bool.eq_iff_iff.mpr
  rw [below_iff, ← minimum_eq]
  simp only [belowMod, sharedMod_eq, minimum, decide_eq_true_eq]

namespace Box

/-- Recheck both recovered rational values using the modular denominator test. -/
def invertMod (b : Box) (x y : ℚ) : Finset (ℕ × ℕ) :=
  ({b.trial x y 0, b.trial x y 1} : Finset (ℕ × ℕ)).filter fun z =>
    (decide (b.Inside z.1 z.2 ∧ z.1 ≤ z.2 ∧ z.2 < 3*z.1) && belowMod z.1 z.2) = true ∧
      row 0 z.1 z.2 = x ∧ row 1 z.1 z.2 = y

/-- Exact agreement at the final local verification. -/
theorem invertMod_eq (b : Box) (x y : ℚ) : b.invertMod x y = b.invert x y := by
  ext z
  rw [invertMod, invert, mem_filter, mem_filter, admissible, belowMod_eq]

/-- Complete local computation with the reduced corner and verification. -/
def pointsMod (b : Box) : Finset (ℕ × ℕ) :=
  match b.fastDigits with
  | none => ∅
  | some (x,y) => b.invertMod (b.third x) (b.fourth x y)

/-- This optimization preserves local successes and failures. -/
theorem pointsMod_eq {b : Box} (hb : b.Valid) (hl : 7 ≤ b.hi) :
    b.pointsMod = b.points := by
  rw [pointsMod, points, fastDigits_eq hb hl]
  cases b.recoverDigits with
  | none => rfl
  | some v => exact invertMod_eq _ _ _

end Box

/-- All tested primes are strictly below eight times the block size. -/
theorem tile_prime_bound {X : ℕ} {z : ℕ × ℕ} (hz : z ∈ indices X)
    {p : ℕ} (hp : p ∈ (tile X z.1 z.2).primes) : p < 8*X := by
  simp only [indices, mem_product, mem_range, Nat.lt_succ_iff] at hz
  have h₁ := (Nat.le_div_iff_mul_le (side_pos X)).mp hz.1
  have h₂ := (Nat.le_div_iff_mul_le (side_pos X)).mp hz.2
  have h := (Box.mem_primes.mp hp).2.1
  simp only [tile, offset] at h
  omega

/-- An exact denominator search using the small prime-power windows. -/
def listMod (X : ℕ) : Finset (ℕ × ℕ) :=
  ((indices X).biUnion fun z => (tile X z.1 z.2).pointsMod).filter
    fun z => X ≤ z.1 ∧ z.1 < 2*X

/-- Agreement with the direct reconstruction even outside the asymptotic
completeness range. -/
theorem listMod_eq {X : ℕ} (hx : 7 ≤ X) : listMod X = denominatorList X := by
  unfold listMod denominatorList
  congr 1
  apply biUnion_congr rfl
  intro z _
  apply Box.pointsMod_eq (tile_valid (by omega) _ _)
  simp only [tile, offset]
  omega

/-- The modular variant computes the exact dyadic list. -/
theorem listMod_spec :
    ∀ᶠ X : ℕ in atTop, ∀ n N : ℕ, (n,N) ∈ listMod X ↔
      X ≤ n ∧ n < 2*X ∧ n ≤ N ∧ N < 3*n ∧ (qmin n N:ℚ) ≤ limit n N := by
  filter_upwards [eventually_ge_atTop (7:ℕ),denominator_spec] with X hx ht
  rwa [listMod_eq hx]

end OddZeta.Search

#lint+ docBlameThm
