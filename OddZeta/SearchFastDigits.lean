module

import Batteries.Tactic.Lint
public import OddZeta.SearchDigitsBridge
public import OddZeta.SearchIntegral
public import OddZeta.SearchWindow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchFastDigits · v0.3.1

Prime-square local data and one exact evaluation of a tile corner.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

/-- No off-band values enter either Chinese remainder reconstruction. -/
theorem decode_congr {S : Finset ℕ} {a b : ℕ → ℤ}
    (ha : ∀ p ∈ S, a p = b p) (h : ℤ) : decode S h a = decode S h b := by
  have ht : lift S a = lift S b := by
    apply sum_congr rfl
    intro p hp
    rw [liftTerm, liftTerm, ha p hp]
  rw [decode, decode, ht]

/-- Euclidean division by p loses just one local digit, whether or not the
input is divisible by p. This covers the arbitrary erroneous entries. -/
theorem quotient_congr {p x y : ℤ} (hp : p ≠ 0) (h : x ≡ y [ZMOD p^2]) :
    x / p ≡ y / p [ZMOD p] := by
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp h
  have he : y = x + p * (p*t) := by rw [sq, mul_assoc] at ht; omega
  rw [he, Int.add_mul_ediv_left _ _ hp, Int.modEq_iff_dvd, add_sub_cancel_left]
  exact dvd_mul_right _ _

/-- Only the last two digits of the first recovered integer are used at
each individual prime on the second pass. -/
def readSmall (S : Finset ℕ) (h : ℤ) (a b c : ℕ → ℤ) : Option (ℤ × ℤ) := do
  let x ← decode S h (low a b)
  let y ← decode S h (fun p => high a b c (x % (p:ℤ)^2) p)
  return (x, y)

/-- Discarding high digits in the first input and first recovered
integer preserves the entire result, including failure. -/
theorem readSmall_eq {S : Finset ℕ} {a b c d e f : ℕ → ℤ}
    (hp : ∀ p ∈ S, p ≠ 0) (ha : ∀ p ∈ S, a p ≡ d p [ZMOD (p:ℤ)^2])
    (hb : ∀ p ∈ S, b p = e p) (hc : ∀ p ∈ S, c p = f p) (h : ℤ) :
    readSmall S h a b c = readPair S h d e f := by
  have h₁ : decode S h (low a b) = decode S h (low d e) := by
    apply decode_congr
    intro p ht
    rw [low, low, hb p ht, solve, solve]
    exact ((ha p ht).of_dvd (dvd_pow_self _ (by decide))).neg.mul_right _
  have h₂ : ∀ x : ℤ, decode S h (fun p => high a b c (x % (p:ℤ)^2) p) =
      decode S h (high d e f x) := by
    intro x
    apply decode_congr
    intro p ht
    rw [high, high, hb p ht, hc p ht, solve, solve]
    have hu := (ha p ht).add ((Int.mod_modEq x ((p:ℤ)^2)).mul_left (e p))
    exact (quotient_congr (by exact_mod_cast hp p ht) hu).neg.mul_right _
  simp only [readSmall, readPair, h₁, h₂]

namespace Box

/-- Compute the corner once and use three rational remainder lists and
two integer remainder lists for both passes. -/
def fastDigits (b : Box) : Option (ℤ × ℤ) :=
  let s := state 4 b.left b.lo
  let r := 60*s.2
  let u := s.1 4
  let v := s.1 3
  let D := b.clearing
  readSmall b.primes b.height
    (fun p => ((D:ℤ) % (p:ℤ)^2) * windowResidue p (8+carry b.lo p) r)
    (fun p => windowResidue p (4+carry b.lo p+4) u)
    (fun p => windowResidue p (4+carry b.lo p+3) v)

/-- Exact equivalence for every valid box, with no condition on the
exceptional set or on existence of an admissible point. -/
theorem fastDigits_eq {b : Box} (hb : b.Valid) (hl : 7 ≤ b.hi) :
    b.fastDigits = b.recoverDigits := by
  have ht : ∀ p ∈ b.primes, 7 < p := fun _ hp => hl.trans_lt (mem_primes.mp hp).1.1
  have hu : ∀ p : ℕ, carry b.lo p ≤ 1 := by
    intro p
    unfold carry
    split <;> omega
  apply readSmall_eq (fun p hp => (b.prime p hp).ne_zero)
  · intro p hp
    let _ : Fact p.Prime := ⟨b.prime p hp⟩
    have hs := (mem_primes.mp hp).1
    have hr := corner_regular (ht p hp) (hb.2.1.trans_lt hs.1)
      (hb.2.2.2.trans_lt hs.2) hb.2.2.1
    have he : rowInput b.lo b.left p =
        (p:ℚ)^(8+carry b.lo p)*(60*(state 4 b.left b.lo).2) := by
      rw [rowInput, row]; ring
    rw [he] at hr
    rw [inputA, he, window_spec (by have := hu p; omega) hr]
    exact (Int.mod_modEq _ _).mul_right _
  · intro p hp
    let _ : Fact p.Prime := ⟨b.prime p hp⟩
    exact window_spec (k := 4+carry b.lo p+4) (by have := hu p; omega)
      (input_regular hb hp (by have := ht p hp; omega) (by decide : 4 ≤ 4))
  · intro p hp
    let _ : Fact p.Prime := ⟨b.prime p hp⟩
    exact window_spec (k := 4+carry b.lo p+3) (by have := hu p; omega)
      (input_regular hb hp (by have := ht p hp; omega) (by decide : 3 ≤ 4))

end Box

end OddZeta.Search

#lint+ docBlameThm
