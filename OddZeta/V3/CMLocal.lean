module

import Batteries.Tactic.Lint
public import OddZeta.V3.CMRatio

import Mathlib.Tactic.NormNum

/-! # CM characters at arbitrary residue degree · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.CM


variable {K : Type} [Field K] [CharZero K]

/-- The trace p+1 minus the point count. The Boolean selects x or 1
on the right of the equation y²+x³=x or y²+x³=1, respectively. -/
def trace (p : ℕ) (four : Bool) : ℤ :=
  (p : ℤ) - (((List.range p).map fun x =>
    ((List.range p).filter fun y =>
      (y*y+x*x*x)%p == (if four then x else 1)%p).length).sum : ℕ)

/-- The point counts at the two primes, by reduction in the kernel. -/
theorem traces :
    trace 5 true = -2 ∧ trace 5 false = 0 ∧
    trace 7 true = 0 ∧ trace 7 false = -4 := by decide +kernel

/-- A local pair, permitting arbitrary positive residue degree.
The exponents can also absorb the powers used to enter a subgroup. -/
structure Local (p : ℕ) (four : Bool) (x y : Kˣ) where
  /-- One eigenvalue before passage to a finite extension. -/
  a : Kˣ
  /-- The conjugate eigenvalue. -/
  b : Kˣ
  /-- The trace of arithmetic Frobenius. -/
  tr : (a : K) + b = (trace p four : K)
  /-- Its determinant. -/
  det : (a : K) * b = (p : K)
  /-- Power of Frobenius. -/
  n : ℕ
  /-- The degree is positive. -/
  positive : 0 < n
  /-- First line on restriction. -/
  fst : x = a^n
  /-- Second line on restriction. -/
  snd : y = b^n

variable {p : ℕ} {four : Bool} {x y : Kˣ}

/-- The ordinary ratio is of infinite order after every finite extension. -/
theorem Local.injective (A : Local p four x y)
    (he : (p=5 ∧ four=true) ∨ (p=7 ∧ four=false)) :
    Function.Injective (fun i : ℤ => (x/y)^i) := by
  have hp : Function.Injective (fun i : ℤ => (A.a / A.b)^i) := by
    apply ordinary
    have ht := A.tr
    have hd := A.det
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · left
      rw [traces.1] at ht
      norm_num at ht hd
      exact ⟨ht,hd⟩
    · right
      rw [traces.2.2.2] at ht
      norm_num at ht hd
      exact ⟨ht,hd⟩
  intro i j hij
  simp only [A.fst,A.snd,← div_pow] at hij
  have hn : (A.n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr A.positive.ne'
  apply mul_left_cancel₀ hn
  apply hp
  simpa only [zpow_mul,zpow_natCast] using hij

omit [CharZero K] in
/-- A trace zero pair disappears after squaring. -/
theorem Local.equal (A : Local p four x y) (hz : trace p four = 0) :
    (x/y)^2 = 1 := by
  have ht := A.tr
  rw [hz,Int.cast_zero] at ht
  have ha : (A.a / A.b)^2 = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,Units.val_div_eq_div_val,Units.val_one,
      eq_neg_of_add_eq_zero_left ht,div_pow,neg_sq,div_self (pow_ne_zero 2 A.b.ne_zero)]
  simp only [A.fst,A.snd,← div_pow]
  rw [pow_right_comm,ha,one_pow]

end OddZeta.V3.CM

#lint+ docBlameThm
