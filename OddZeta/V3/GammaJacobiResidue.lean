module

import Batteries.Tactic.Lint
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Sum

/-! # The local degree window for a reduced Jacobi sum · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GammaToric

open Finset
open scoped Classical

variable {p a b i : ℕ} [Fact p.Prime]

/-- A Jacobi sum with the cohomological sign, reduced at the chosen
place. The zero term of the first factor is omitted. -/
def residue (p a b : ℕ) [Fact p.Prime] : ZMod p :=
  -∑ x : (ZMod p)ˣ, (x : ZMod p)^a * (1-(x : ZMod p))^b

/-- Binomial reduction before using the degree window. -/
theorem expand (a b : ℕ) :
    residue p a b = ∑ i ∈ range (b+1),
      if p-1 ∣ a+i then (-1 : ZMod p)^i * (b.choose i : ZMod p) else 0 := by
  have hh (x : (ZMod p)ˣ) :
      (x : ZMod p)^a * (1-(x : ZMod p))^b =
      ∑ i ∈ range (b+1), (x : ZMod p)^(a+i) * ((-1)^i * (b.choose i : ZMod p)) := by
    rw [sub_eq_neg_add,add_pow,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [one_pow,neg_pow,pow_add]
    ring
  unfold residue
  simp_rw [hh]
  rw [sum_comm,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul,FiniteField.sum_pow_units,ZMod.card]
  split <;> simp

/-- Below p a nonzero binomial coefficient cannot vanish modulo p. -/
theorem choose_ne (hi : i ≤ b) (hb : b < p) :
    (b.choose i : ZMod p) ≠ 0 := by
  intro he
  have h := (ZMod.natCast_eq_zero_iff _ _).mp he
  have hp : p ∣ b.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hi]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
  exact (not_le.mpr hb) ((Fact.out : p.Prime).dvd_factorial.mp hp)

omit [Fact p.Prime] in
/-- In the range needed here the only allowable positive multiple
of the order of the residue group is the order itself. -/
theorem single (ha : 0 < a) (ha' : a < p-1) (hb : b < p-1)
    (hi : i ≤ b) (hd : p-1 ∣ a+i) : a+i = p-1 := by
  obtain ⟨k,hk⟩ := hd
  by_cases hk' : k ≤ 1
  · rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · simp at hk
      omega
    · simpa using hk
  have h := Nat.mul_le_mul_left (p-1) (show 2 ≤ k by omega)
  omega

/-- Exact vanishing criterion for a split-prime Jacobi sum. The
case of a trivial product character is not used on Fermat H¹. -/
theorem residue_zero_iff (ha : 0 < a) (ha' : a < p-1) (hb : b < p-1) :
    residue p a b = 0 ↔ a+b < p-1 := by
  rw [expand]
  constructor
  · intro h
    by_contra! hle
    let i := p-1-a
    have hi : i ≤ b := by dsimp [i]; omega
    have he : a+i = p-1 := by dsimp [i]; omega
    rw [sum_eq_single_of_mem i (mem_range.mpr (by omega))] at h
    · rw [ite_eq_left (dvd_of_eq he.symm)] at h
      exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (choose_ne hi (by omega))) h
    · intro j hj hn
      apply ite_eq_right
      intro hd
      have := single ha ha' hb (Nat.le_of_lt_succ (mem_range.mp hj)) hd
      omega
  · intro h
    refine sum_eq_zero fun j hj => ite_eq_right ?_
    intro hd
    have := single ha ha' hb (Nat.le_of_lt_succ (mem_range.mp hj)) hd
    have := mem_range.mp hj
    omega

end OddZeta.V3.GammaToric

#lint+ docBlameThm
