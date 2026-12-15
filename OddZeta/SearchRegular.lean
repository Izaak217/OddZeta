module

import Batteries.Tactic.Lint
public import OddZeta.SearchStep
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchRegular · v0.3.1

Prime integrality of every forward multiplier and every coefficient in the corner expansion.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

open Kernel Kernel.Den PowerSeries

/-- A prime has no positive multiple below twice itself other than itself. -/
theorem single_multiple {p x : ℕ} (hx : 0 < x) (hx' : x < 2*p) (hd : p ∣ x) :
    x = p := by
  obtain ⟨d,rfl⟩ := hd
  have h : d < 2 := Nat.lt_of_mul_lt_mul_left (by rwa [mul_comm 2] at hx')
  have hd := Nat.pos_of_mul_pos_left hx
  rw [show d = 1 by omega, mul_one]

variable {p : ℕ} [hp : Fact p.Prime]

/-- Coefficientwise integrality of the inverse pole at a unit. -/
theorem pole_regular {u : ℕ} (hu : ¬p ∣ u) : Match p (pole u) (pole u) := by
  intro k
  rw [pole_coeff]
  exact Agree.one.div ((Agree.nat u).pow _) ((Good.nat hu).pow _)

/-- Every translation polynomial is integral. -/
theorem D_regular (u : ℕ) : Match p (D u) (D u) :=
  (Match.const (Agree.nat u)).sub Match.var

/-- The same integrality statement for finite series sums. -/
theorem regular_sum {s : Finset ℕ} {f : ℕ → ℚ⟦X⟧} (h : ∀ i ∈ s, Match p (f i) (f i)) :
    Match p (∑ i ∈ s, f i) (∑ i ∈ s, f i) := by
  intro k
  rw [map_sum]
  exact Agree.sum (fun i hi => h i hi k)

namespace Box

omit [Fact p.Prime] in
/-- Each new terminal pole lies strictly between p and 2p. -/
theorem final_unit {b : Box} (hp' : p ∈ b.primes) {j u : ℕ} {o : Bool}
    (h : b.Legal j u o) : ¬ p ∣ u+(j+1) := by
  have ht := mem_primes.mp hp'
  have hu : b.lo + b.left < u+(j+1) ∧ u+(j+1) ≤ b.hi+b.right := by
    obtain ⟨hs,hh⟩ := h
    unfold Inside at hs
    split at hh <;> omega
  intro hd
  have he := single_multiple (by omega : 0 < u+(j+1)) (by omega) hd
  omega

omit [Fact p.Prime] in
/-- The omitted central interval keeps the order multiplier invertible. -/
theorem order_unit {b : Box} (hp' : p ∈ b.primes) (hl : 2 < p) {j u : ℕ}
    (h : b.Legal j u true) : ¬ p ∣ 4*j+2 := by
  have ht := mem_primes.mp hp'
  have hj := h.1.1
  have hj' : j < b.hi := h.2
  rw [show 4*j+2 = 2*(2*j+1) by omega, ht.2.2.1.dvd_mul]
  rintro (hd | hd)
  · exact hl.not_ge (Nat.le_of_dvd (by decide : 0 < 2) hd)
  · have he := single_multiple (by omega : 0 < 2*j+1) (by omega) hd
    omega

/-- A legal start ratio has no denominators divisible by the chosen prime. -/
theorem start_regular {b : Box} (hp' : p ∈ b.primes) {j u : ℕ} (h : b.Legal j u false) :
    Match p (startRatio j u) (startRatio j u) :=
  ((D_regular u).pow _).mul ((pole_regular (final_unit hp' h)).pow _)

/-- A legal order ratio has no denominators divisible by the chosen prime. -/
theorem order_regular {b : Box} (hp' : p ∈ b.primes) (hl : 2 < p)
    {j u : ℕ} (h : b.Legal j u true) : Match p (orderRatio j u) (orderRatio j u) :=
  (Match.const (((Agree.nat (j+1)).pow 5).neg.div (Agree.nat _)
    (Good.nat (order_unit hp' hl h)))).mul ((pole_regular (final_unit hp' h)).pow _)

/-- The two step types are integral coefficientwise. -/
theorem step_regular {b : Box} (hp' : p ∈ b.primes) (hl : 2 < p)
    {j u : ℕ} {o : Bool} (h : b.Legal j u o) : Match p (step j u o) (step j u o) := by
  cases o with
  | false =>
    have h₂ : Match p 2 2 := by simpa only [Nat.cast_ofNat] using Match.nat (p := p) 2
    exact (h₂.mul (D_regular u)).add (Match.nat j)
  | true =>
    exact (Match.const (Good.nat (order_unit hp' hl h)).inv.refl).mul
      ((Match.nat (j+1)).cert_match (D_regular u))

/-- Every intermediate relative kernel is integral. -/
theorem transition_regular {b : Box} (hp' : p ∈ b.primes) (hl : 2 < p) {j u : ℕ}
    (h : b.Inside j u) : Match p (b.transition j u) (b.transition j u) :=
  (Match.prod (fun _ hi => start_regular hp' (legal_start h hi))).mul
    (Match.prod (fun _ hi => order_regular hp' hl (legal_order h hi)))

/-- Every path summand is integral. -/
theorem piece_regular {b : Box} (hp' : p ∈ b.primes) (hl : 2 < p) {j u : ℕ}
    {o : Bool} (h : b.Legal j u o) : Match p (b.piece j u o) (b.piece j u o) :=
  (transition_regular hp' hl h.1).mul (step_regular hp' hl h)

/-- The accumulated series is integral at every prime used by the decoder. -/
theorem transfer_regular {b : Box} (hp' : p ∈ b.primes) (hl : 2 < p) {n N : ℕ}
    (h : b.Inside n N) : Match p (b.transfer n N) (b.transfer n N) :=
  (regular_sum (fun _ hi => piece_regular hp' hl (legal_start h hi))).add
    (regular_sum (fun _ hi => piece_regular hp' hl (legal_order h hi)))

end Box

end OddZeta.Search

#lint+ docBlameThm
