module

import Batteries.Tactic.Lint
public import OddZeta.SearchSignal
public import OddZeta.SearchHeight
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchDigitsBridge · v0.3.1

Executable two-list input from the true corner and unconditional decoding under the explicit size gap.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

open Kernel Kernel.Den PowerSeries

/-- Convert the cleared prime-square expansion into an ordinary integer signal
using the executable rational residue procedure. -/
theorem integer_signal {p : ℕ} [Fact p.Prime] {a b c x y r : ℚ} {D X Y : ℤ}
    (ha : Agree p a a) (hb : Agree p b b) (hc : Agree p c c) (hr : Agree p r r)
    (hx : (X:ℚ) = D*x) (hy : (Y:ℚ) = D*y)
    (hs : a+b*x+(p:ℚ)*c*y = (p:ℚ)^2*r) :
    (p:ℤ)^2 ∣ D * residue p a + residue p b * X + (p:ℤ) * residue p c * Y := by
  obtain ⟨u,hu,heu⟩ := residue_spec ha
  obtain ⟨v,hv,hev⟩ := residue_spec hb
  obtain ⟨w,hw,hew⟩ := residue_spec hc
  have hh : (D:ℚ)*a + b*X + p*c*Y = (p:ℚ)^2*(D*r) := by
    rw [hx, hy]
    linear_combination (D:ℚ) * hs
  rw [heu, hev, hew] at hh
  apply local_square (((((Agree.int D).mul hr).sub ((Agree.int D).mul hu)).sub
    (hv.mul (Agree.int X))).sub (((Agree.nat p).mul hw).mul (Agree.int Y)))
  push_cast
  linear_combination hh

namespace Box

/-- First integer coefficient in the congruence. -/
def inputA (b : Box) (p : ℕ) : ℤ := (b.clearing:ℤ) * residue p (rowInput b.lo b.left p)

/-- Coefficient of the first unknown integer. -/
def inputB (b : Box) (p : ℕ) : ℤ := residue p (kernelInput b.lo b.left p 4)

/-- Coefficient of the second unknown integer, before its factor of p. -/
def inputC (b : Box) (p : ℕ) : ℤ := residue p (kernelInput b.lo b.left p 3)

/-- Both unknown integers are recovered from the lower corner only. -/
def recoverDigits (b : Box) : Option (ℤ × ℤ) :=
  readPair b.primes b.height b.inputA b.inputB b.inputC

/-- The computed coefficients multiplying the two digits are units. -/
theorem inputs_coprime {b : Box} (hb : b.Valid) {p : ℕ} (hp : p ∈ b.primes)
    (hl : 7 < p) : IsCoprime (b.inputB p) (p:ℤ) ∧ IsCoprime (b.inputC p) (p:ℤ) := by
  have ht := mem_primes.mp hp
  let _ : Fact p.Prime := ⟨ht.2.2.1⟩
  unfold Valid at hb
  have hu := fun i (hi : i = 3 ∨ i = 4) =>
    residue_coprime (input_unit hl (by omega : b.lo < p) (by omega : b.left < p)
      (by omega) (by omega) hi)
  exact ⟨hu 4 (.inr rfl), hu 3 (.inl rfl)⟩

/-- At a good prime the actual corner data determine the required signal. -/
theorem signal {b : Box} (hb : b.Valid) {n N : ℕ} (h : b.Inside n N)
    {p : ℕ} (hp : p ∈ b.primes) (hl : 7 < p) (hg : p ∉ heavy n N) :
    (p:ℤ)^2 ∣ b.inputA p + b.inputB p * b.digit n N 0 +
      (p:ℤ)*b.inputC p * b.digit n N 1 := by
  let _ : Fact p.Prime := ⟨b.prime p hp⟩
  apply integer_signal (rowInput_regular hb h hp hl hg)
    (input_regular hb hp (by omega) (by decide : 4 ≤ 4))
    (input_regular hb hp (by omega) (by decide : 3 ≤ 4))
    (remainder_regular hb h hp hl hg) _ _ (signal_eq hb h p)
  · rw [Int.cast_natCast]
    exact digit_eq hb h (by decide)
  · rw [Int.cast_natCast]
    exact digit_eq hb h (by decide)

/-- The arithmetic condition on the product of primes accepted by both
rounds. This predicate is used only by the proof of completeness. -/
def Gap (b : Box) (n N : ℕ) : Prop :=
  4*(modulus b.primes:ℤ)*b.height < (modulus (b.primes \ heavy n N):ℤ)^2

/-- Exact simultaneous recovery. Neither the target nor the set of failed
primes occurs as an input to the algorithm. -/
theorem recoverDigits_spec {b : Box} (hb : b.Valid) (hl : 7 ≤ b.hi) {n N : ℕ}
    (h : b.Inside n N) (hg : b.Gap n N) :
    b.recoverDigits = some (b.digit n N 0, b.digit n N 1) := by
  have hs : ∀ p ∈ b.primes, 7 < p := fun _ hp => hl.trans_lt (mem_primes.mp hp).1.1
  apply readPair_spec b.prime (Finset.sdiff_subset (s := b.primes) (t := heavy n N))
    (digit_bound hb h (by decide)) (digit_bound hb h (by decide))
    (by exact_mod_cast height_pos hb) hg
  · intro p hp
    have ht := (mem_sdiff.mp hp).1
    exact (inputs_coprime hb ht (hs p ht)).1
  · intro p hp
    have ht := (mem_sdiff.mp hp).1
    exact (inputs_coprime hb ht (hs p ht)).2
  · intro p hp
    obtain ⟨ht,hu⟩ := mem_sdiff.mp hp
    exact signal hb h ht (hs p ht) hu

end Box

end OddZeta.Search

#lint+ docBlameThm
