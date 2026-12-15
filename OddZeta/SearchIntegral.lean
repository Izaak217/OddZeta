module

import Batteries.Tactic.Lint
public import OddZeta.SearchLocal
public import OddZeta.SearchRegular
public import OddZeta.SearchCorner
public import OddZeta.SingleRowSmooth
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchIntegral · v0.3.1

Local arithmetic at every selected prime, including erroneous positions where reconstruction does not require it.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

open Kernel Kernel.Den

namespace Box

/-- The prime band misses every integer in each of the four strips. -/
theorem strip_unit {b : Box} (hb : b.Valid) {p j : ℕ} (hp : p ∈ b.primes)
    (hj : j ∈ b.strips) : ¬p ∣ j := by
  have hh := strips_pos hb hj
  have ht := mem_primes.mp hp
  simp only [strips, mem_union, mem_Ico, mem_Ioc] at hj
  unfold Valid at hb
  intro hd
  have he := single_multiple hh (by omega : j < 2*p) hd
  omega

/-- The exact common lcm does not contain a selected prime. -/
theorem common_unit {b : Box} (hb : b.Valid) {p : ℕ} (hp : p ∈ b.primes) :
    ¬p ∣ b.common := by
  intro hd
  obtain ⟨j,hj,h⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp (b.prime p hp)) id).mp
    (hd.trans (lcm_dvd_prod _ _))
  exact strip_unit hb hp hj h

/-- The full clearing factor is invertible at every selected odd prime. -/
theorem clearing_unit {b : Box} (hb : b.Valid) {p : ℕ} (hp : p ∈ b.primes)
    (hl : 2 < p) : ¬p ∣ b.clearing := by
  have h := b.prime p hp
  rw [clearing, h.dvd_mul]
  rintro (h₁ | h₂)
  · exact hl.not_ge (Nat.le_of_dvd (by decide : 0 < 2) (h.dvd_of_dvd_pow h₁))
  · exact common_unit hb hp (h.dvd_of_dvd_pow h₂)

end Box

variable {p : ℕ} [hp : Fact p.Prime]

/-- At primes above seven the normalization 60 contributes no valuation. -/
theorem scale_unit (hl : 7 < p) : ¬p ∣ orderScale 4 := by
  rw [show orderScale 4 = 2*2*3*5 by decide]
  simp only [hp.out.dvd_mul]
  have h₂ := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p)
  have h₃ := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < p)
  have h₅ := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5) (by omega : 5 < p)
  tauto

/-- The unreduced target at the corner needs at most eight powers plus
the single central carry. This uses the original row clearing, independently
of any nearby target or any assumption on the exceptional set. -/
theorem corner_cap {n u : ℕ} (hl : 7 < p) (hn : n < p) (hu : u < p)
    (hu' : 0 < u) : (R 4 u n).den.factorization p ≤ 8 + carry n p := by
  have hd := SingleRow.den_whole (SingleRow.sharp_pos 4 (u+n) n)
    (SingleRow.sharp_row hu' (by omega : u+n ≤ u+n+1) 4)
  have hf := Nat.factorization_le_factorization_of_dvd_right (a := p) hd
    (Rat.den_ne_zero _) (SingleRow.sharp_pos _ _ _).ne'
  have hk : Nat.log p (u+n) < 2 := Nat.log_lt_of_lt_pow' (by decide)
    (by rw [sq]; exact small_sum hn hu)
  have he : 2*n < p*p := by rw [two_mul]; exact small_sum hn hn
  have ht : n.centralBinom.factorization p = carry n p := by
    rw [Nat.factorization_def _ hp.out, central_value he, Nat.mod_eq_of_lt hn]
    rfl
  have hm := pow_ne_zero (4+4) (Nat.lcmUpto_ne_zero (u+n))
  rw [SingleRow.sharp, Nat.factorization_mul
    (mul_ne_zero (SingleRow.scale_positive 4).ne' hm) (Nat.centralBinom_ne_zero _),
    Finsupp.add_apply, Nat.factorization_mul (SingleRow.scale_positive 4).ne' hm,
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (scale_unit hl),
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.factorization_lcmUpto _ hp.out,
    ht] at hf
  omega

/-- All the computed corner rows are integral, even at bad primes. -/
theorem corner_regular {n u : ℕ} (hl : 7 < p) (hn : n < p) (hu : u < p)
    (hu' : 0 < u) : Agree p (rowInput n u p) (rowInput n u p) := by
  rw [rowInput, row_eq, mul_assoc]
  exact (Good.sixty hl).refl.mul (scaled_regular (corner_cap hl hn hu hu'))

end OddZeta.Search

#lint+ docBlameThm
