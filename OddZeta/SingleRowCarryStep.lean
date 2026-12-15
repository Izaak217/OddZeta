module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowLucas
public import OddZeta.SingleRowSteps
/-! # OddZeta.SingleRowCarryStep · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den

/-- An integral summand of the order-independent carry sum. -/
def carryTerm (b j : ℕ) : ℤ := (2*(j:ℤ)-b)*(b.choose j:ℤ)^4

/-- Order-independent carry sum. At a+b=p the summation is empty. -/
def carrySum (p b a : ℕ) : ℤ := ∑ j ∈ range (a+b-p), carryTerm b j

/-- The boundary carry residue is exactly zero. -/
theorem carry_boundary {a b p : ℕ} (h : a+b=p) : carrySum p b a = 0 := by
  simp [carrySum,h]

variable {p ℓ m b n u j k : ℕ} [hp : Fact p.Prime]

/-- The normalizing constant is invertible above s−1. -/
theorem scale_unit (h : k+2 < p) : Good p (scale k) := by
  have h₁ := Good.small (p:=p) (by omega : 0<k+1) (by omega)
  have h₂ := Good.small (by omega) h
  rw [Nat.cast_add,Nat.cast_one] at h₁
  rw [Nat.cast_add,Nat.cast_ofNat] at h₂
  exact ((Good.two (by omega)).mul h₁).mul h₂

omit hp in
/-- Identify the multiples of p in an intermediate start interval. -/
theorem carry_cut (hb : b < p) (hn : n = p*m+b) (hu : u+b=p*(ℓ+1)) (hj : j ≤ b) :
    Cut p (u+j) (n+1) ℓ (m+1) := by
  simp only [Nat.mul_add,Nat.mul_one] at hu
  constructor <;> first | omega | (simp only [Nat.mul_add,Nat.mul_one]; omega)

/-- The start-step multiplier reduces to the signed linear factor in S. -/
theorem carry_linear (hn : n = p*m+b) (hu : u+b=p*(ℓ+1)) (j : ℕ) :
    Agree p ((n+2*(u+j):ℕ):ℚ) (2*(j:ℚ)-b) := by
  have he : ((n+2*(u+j):ℕ):ℚ) = (p:ℚ)*((m+2*(ℓ+1):ℕ):ℚ)+2*j-b := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (show n+2*(u+j)+b=p*(m+2*(ℓ+1))+2*j by
      rw [Nat.mul_add p m,Nat.mul_left_comm p 2,← hu,hn]; ring)
  rw [he]
  have ht := ((Agree.prime (p:=p)).mul (Agree.nat (m+2*(ℓ+1)))).add (Agree.nat (2*j))
  simpa only [zero_mul,zero_add,Nat.cast_mul,Nat.cast_ofNat] using ht.sub (Agree.nat b)

/-- The complete start step at a carry. -/
theorem carry_step (k : ℕ) (hb : b < p) (hn : n = p*m+b) (hs : ℓ+m+1 < p)
    (hu : u+b=p*(ℓ+1)) (hj : j ≤ b) :
    Agree p (scale k*Z n*(p:ℚ)^(k+4)*(R k (u+j+1) n - R k (u+j) n))
      (seed k ℓ (m+1) / (digit ℓ m:ℚ)^4 * carryTerm b j) := by
  have hc := carry_cut hb hn hu hj
  have hy : 0 < u+j := Nat.zero_le _ |>.trans_lt hc.left
  have ht := normalized_step hy hc (by omega) (linear_match n _) (step_start k n hy)
  have hm := (carry_factor hb hn hs hu hj).mul ht
  have hz := (band_reduction hc (by omega) k).symm.left
  have hz' : Agree p (seed k ℓ (m+1)) (seed k ℓ (m+1)) := hz
  have hf := (carry_factor hb hn hs hu hj).symm.left
  have hw := hm.trans (hf.mul ((carry_linear hn hu j).mul hz'))
  convert hw using 1
  · rw [← base_factor n hy,pow_add,readScale]
    ring
  · rw [carryTerm,Int.cast_mul,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
      Int.cast_natCast,Int.cast_natCast,Int.cast_pow,Int.cast_natCast,div_pow]
    ring

end OddZeta.SingleRow

#lint+ docBlameThm

