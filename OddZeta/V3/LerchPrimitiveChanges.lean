module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveGauss
public import OddZeta.V3.LerchPrimitiveFixes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact alternatives for signs over an odd cyclotomic level · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


open Ordinary

variable {m p : ℕ} [NeZero m] [Fact p.Prime] {q : Nat.Primes} {σ : Gamma}

/-- The action negates a square root while fixing the order-m phases. -/
def Changes (p m : ℕ) : Prop :=
  ∃ σ : Gamma, Fixes σ m ∧ ∀ y : AlgNumbers, y ^ 2 = p → σ y = -y

/-- An automorphism fixing the p-th roots fixes the Gauss sum too. -/
theorem Fixes.gauss (h : Fixes σ p) : σ (oddGauss p) = oddGauss p := by
  have hm : Multiplier σ p 1 := by
    intro i
    rw [Nat.cast_one, mul_one]
    exact h _ (ph_pow i)
  rw [gauss_action hm 1 (by rw [Nat.cast_one,Units.val_one]), Units.val_one,
    map_one,Int.cast_one,one_mul]

/-- For primes three modulo four use the correction by the fourth root
of unity. This works even if p divides the odd conductor. -/
theorem changes_three (hm : Odd m) (hp : p ≠ 2) (hn : p % 4 = 3) :
    Changes p m := by
  have ho : Odd p := Nat.odd_iff.mpr (by omega)
  obtain ⟨σ,hσ,hi⟩ := negate_imaginary (hm.mul ho)
  have hg := (hσ.of_dvd (dvd_mul_left p m)).gauss
  have hs : (imaginary * oddGauss p) ^ 2 = (p : AlgNumbers) := by
    rw [mul_pow,imaginary_sq,gauss_square hp,ite_eq_left hn,neg_mul_neg,one_mul]
  refine ⟨σ,hσ.of_dvd (dvd_mul_right m p),fun y hy =>
    transfer_neg (x := imaginary * oddGauss p) ?_ (hy.trans hs.symm)⟩
  rw [map_mul,hi,hg,neg_mul]

/-- For a prime one modulo four an independent sign is obtained from
a nonsquare power action when the prime does not divide the conductor. -/
theorem changes_one (hp : p ≠ 2) (hn : p % 4 ≠ 3) (hd : ¬p ∣ m) :
    Changes p m := by
  have hf : ringChar (ZMod p) ≠ 2 := by rw [ringChar_zmod_n]; exact hp
  obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one' hf
  have hc : m.Coprime p := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hd).symm
  obtain ⟨σ,d,hσ,hp',hd'⟩ := common_action hc a
  have hs : oddGauss p ^ 2 = (p : AlgNumbers) := by rw [gauss_square hp,ite_eq_right hn]
  refine ⟨σ,hσ,fun y hy => transfer_neg (x := oddGauss p) ?_ (hy.trans hs.symm)⟩
  rw [gauss_action hp' a hd',ha,Int.cast_neg,Int.cast_one,neg_one_mul]

/-- Unless the entire sign can be reversed over an odd order m, the
rational prime divides m and is five or at least thirteen. -/
theorem changes_or_split (q : Nat.Primes) (hm : Odd m) :
    Changes q.val m ∨ q.val ∣ m ∧ (q.val = 5 ∨ 13 ≤ q.val) := by
  have : Fact q.val.Prime := ⟨q.property⟩
  by_cases he : q.val = 2
  · left
    rw [he,Changes]
    simpa only [Nat.cast_ofNat] using negate_two hm
  by_cases hn : q.val % 4 = 3
  · exact Or.inl (changes_three hm he hn)
  by_cases hd : q.val ∣ m
  · have hp := q.property.two_le
    have ho := Nat.odd_iff.mp (q.property.odd_of_ne_two he)
    have h9 : q.val ≠ 9 := fun h => (by decide : ¬Nat.Prime 9) (h ▸ q.property)
    exact Or.inr ⟨hd,by omega⟩
  · exact Or.inl (changes_one he hn hd)

omit [NeZero m] in
/-- Over an odd conductor, fixing the square phase also fixes its
chosen sign lift, before the radical sign is applied. -/
theorem Fixes.half (hf : Fixes σ m) (hm : Odd m) {η : AlgNumbers} (h : (η ^ 2) ^ m = 1) :
    σ η = η := by
  have he : (η ^ m) ^ 2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul,h]
  have hfix : σ (η ^ m) = η ^ m := by
    rcases sq_eq_one_iff.mp he with h | h <;> simp only [h,map_one,map_neg]
  have hs : σ η ^ 2 = η ^ 2 := by rw [← map_pow, hf _ h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · exact h
  · rw [map_pow,h,hm.neg_pow] at hfix
    have h₀ : η ^ m = 0 := neg_eq_self.mp hfix
    rw [h₀,zero_pow (by decide : 2 ≠ 0)] at he
    exact (zero_ne_one he).elim

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
