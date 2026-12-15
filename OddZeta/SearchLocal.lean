module

import Batteries.Tactic.Lint
public import OddZeta.SearchGrid
public import OddZeta.Residues
public import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchLocal · v0.3.1

Reduction modulo prime squares on the rational numbers with invertible denominators.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

open Kernel.Den

/-- Compute the canonical residue modulo the prime square. -/
def residue (p : ℕ) (x : ℚ) : ℤ := solve x.num x.den ((p:ℤ)^2)

variable {p : ℕ} [hp : Fact p.Prime] {x : ℚ}

omit [Fact p.Prime] in
/-- Any rational having a reduction has prime-to-p reduced denominator. -/
theorem denominator_unit (hx : Agree p x x) : ¬ p ∣ x.den := by
  obtain ⟨_,⟨m,d,hd,he,_⟩,_⟩ := hx
  have hd' : d ≠ 0 := by
    intro hz
    exact hd (by rw [hz, Int.cast_zero])
  have he' : x = (m:ℚ) / d := (eq_div_iff (by exact_mod_cast hd')).mpr he
  have hv : (x.den:ℤ) ∣ d := by
    rw [he', ← Rat.divInt_eq_div]
    exact Rat.den_dvd _ _
  intro h
  exact hd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mpr
    ((show (p:ℤ) ∣ x.den by exact_mod_cast h).trans hv))

/-- A rational reduction implies Bezout invertibility modulo all powers. -/
theorem denominator_coprime (hx : Agree p x x) : IsCoprime (x.den:ℤ) (p:ℤ) := by
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast,
    Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
  exact denominator_unit hx

/-- The order of the denominator controls the exponent required for reduction. -/
theorem scaled_regular {d : ℕ} (hd : x.den.factorization p ≤ d) :
    Agree p ((p:ℚ)^d*x) ((p:ℚ)^d*x) := by
  obtain ⟨v,z,hz,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd x.den_ne_zero p hp.out.ne_one
  have hz' : z ≠ 0 := fun h => hz (by rw [h]; exact dvd_zero p)
  have hv : v ≤ d := by
    rw [he, Nat.factorization_mul (pow_ne_zero _ hp.out.ne_zero) hz', Finsupp.add_apply,
      hp.out.factorization_pow, Finsupp.single_eq_same] at hd
    omega
  have ht : (p:ℚ)^d*x = (p:ℚ)^(d-v)*(x.num / (z:ℚ)) := by
    have hp' : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    calc
      _ = (p:ℚ)^d*((x.num:ℚ)/x.den) := by rw [Rat.num_div_den]
      _ = _ := by rw [he, Nat.cast_mul, Nat.cast_pow, pow_sub₀ _ hp' hv]; ring
  rw [ht]
  exact ((Agree.nat p).pow _).mul ((Agree.int _).div (Agree.nat _) (Good.nat hz))

/-- The exact remainder after a prime-square lift is a multiple of the
square in the local ring. -/
theorem residue_spec (hx : Agree p x x) :
    ∃ t : ℚ, Agree p t t ∧ x = (residue p x:ℚ) + (p:ℚ)^2*t := by
  obtain ⟨z,hz⟩ := solve_spec x.num
    (show IsCoprime (x.den:ℤ) ((p:ℤ)^2) from (denominator_coprime hx).pow_right)
  change x.num - residue p x * x.den = (p:ℤ)^2*z at hz
  refine ⟨(z:ℚ)/x.den, (Agree.int _).div (Agree.nat _) (Good.nat (denominator_unit hx)), ?_⟩
  have hz' := congrArg (Int.cast : ℤ → ℚ) hz
  push_cast at hz'
  have h : (x.den:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
  apply mul_right_cancel₀ h
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ h]
  have he := (div_eq_iff h).mp (Rat.num_div_den x)
  linear_combination hz' - he

/-- Nonzero reduction is preserved by the chosen prime-square representative. -/
theorem residue_coprime (hx : Good p x) : IsCoprime (residue p x) (p:ℤ) := by
  obtain ⟨z,hz,he⟩ := residue_spec hx.refl
  have hs : Agree p x (residue p x:ℚ) := by
    have h := (Agree.int (p := p) (residue p x)).add (hz.kill_pow (by decide : 0 < 2))
    rwa [add_zero, ← he] at h
  obtain ⟨a,ha,hn⟩ := hs.symm.good hx
  have hu := ha.unique (Red.int (residue p x))
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Nat.coprime_comm,
    hp.out.coprime_iff_not_dvd]
  intro h
  exact hn (hu.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.natCast_dvd.mpr h)))

/-- A local prime-square identity for an ordinary integer gives exact divisibility. -/
theorem local_square {z : ℤ} (hx : Agree p x x) (he : (z:ℚ) = (p:ℚ)^2*x) :
    (p:ℤ)^2 ∣ z := by
  have hc : IsCoprime ((p:ℤ)^2) (x.den:ℤ) := (denominator_coprime hx).symm.pow_left
  apply hc.dvd_of_dvd_mul_right
  refine ⟨x.num, ?_⟩
  have h : (x.den:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [he, mul_assoc, ← (div_eq_iff h).mp (Rat.num_div_den x)]

end OddZeta.Search

#lint+ docBlameThm
