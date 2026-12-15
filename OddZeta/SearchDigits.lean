module

import Batteries.Tactic.Lint
public import OddZeta.SearchCRT
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchDigits · v0.3.1

Recover both bounded coefficients without assuming independence of errors.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

/-- First modular list from the corner data. -/
def low (a b : ℕ → ℤ) (p : ℕ) : ℤ := solve (-a p) (b p) p

/-- Second modular list after a successful first decoding. The quotient
defaults to Euclidean division even on an erroneous entry. -/
def high (a b c : ℕ → ℤ) (x : ℤ) (p : ℕ) : ℤ :=
  solve (-((a p + b p*x) / p)) (c p) p

/-- Two decodings with the second list formed only after obtaining the first
integer. A failed integrality or height check rejects the current box. -/
def readPair (S : Finset ℕ) (h : ℤ) (a b c : ℕ → ℤ) : Option (ℤ × ℤ) := do
  let x ← decode S h (low a b)
  let y ← decode S h (high a b c x)
  return (x, y)

/-- Modulo a good prime, the first list is correct. -/
theorem low_spec {a b c : ℕ → ℤ} {x y : ℤ} {p : ℕ} (hb : IsCoprime (b p) (p:ℤ))
    (hs : (p:ℤ)^2 ∣ a p + b p*x + p*c p*y) : (p:ℤ) ∣ low a b p - x := by
  obtain ⟨i,hi⟩ := solve_spec (-a p) hb
  obtain ⟨j,hj⟩ := hs
  apply hb.symm.dvd_of_dvd_mul_left
  refine ⟨-i-p*j+c p*y, ?_⟩
  unfold low
  linear_combination -hi - hj

/-- Dividing by the prime after the first decoding gives the correct next digit. -/
theorem high_spec {a b c : ℕ → ℤ} {x y : ℤ} {p : ℕ} (hp : p ≠ 0)
    (hc : IsCoprime (c p) (p:ℤ)) (hs : (p:ℤ)^2 ∣ a p + b p*x + p*c p*y) :
    (p:ℤ) ∣ high a b c x p - y := by
  obtain ⟨i,hi⟩ := solve_spec (-((a p + b p*x) / p)) hc
  obtain ⟨j,hj⟩ := hs
  have he : (a p + b p*x) / p = (p:ℤ)*j-c p*y := by
    have he' : a p + b p*x = (p:ℤ) * (p*j-c p*y) := by linear_combination hj
    rw [he', Int.mul_ediv_cancel_left _ (by exact_mod_cast hp)]
  apply hc.symm.dvd_of_dvd_mul_left
  refine ⟨-i-j, ?_⟩
  unfold high
  linear_combination -hi - he

/-- Complete recovery with arbitrary errors off a *single* unknown good set. -/
theorem readPair_spec {G S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p) (hg : G ⊆ S)
    {a b c : ℕ → ℤ} {h x y : ℤ} (hx : x^2 ≤ h^2) (hy : y^2 ≤ h^2)
    (hh : 0 < h) (hgap : 4*(modulus S:ℤ)*h < (modulus G:ℤ)^2)
    (hb : ∀ p ∈ G, IsCoprime (b p) (p:ℤ)) (hc : ∀ p ∈ G, IsCoprime (c p) (p:ℤ))
    (hs : ∀ p ∈ G, (p:ℤ)^2 ∣ a p + b p*x + p*c p*y) :
    readPair S h a b c = some (x, y) := by
  have he : decode S h (low a b) = some x :=
    decode_spec hp hg hx hh hgap (fun p h => low_spec (hb p h) (hs p h))
  have he' : decode S h (high a b c x) = some y :=
    decode_spec hp hg hy hh hgap fun p h =>
      high_spec (hp p (hg h)).ne_zero (hc p h) (hs p h)
  simp [readPair, he, he']

end OddZeta.Search

#lint+ docBlameThm
