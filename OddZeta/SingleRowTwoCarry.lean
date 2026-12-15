module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowUnitTransfer
import Mathlib.Tactic.LinearCombination
/-! # OddZeta.SingleRowTwoCarry · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den

/-- All summands are compared on a common signed rational scale. -/
theorem read_raw {A n : ℕ} (hA : 0 < A) (hn : 0 < n) (p k e i t : ℕ) (x : ℚ) :
    readScale p k n (A*n) * x =
      (-1:ℚ)^i * rawTransfer A n e i t *
        (readScale p k (n+i) (A*(n+i)+e+t) * (((4*(n+i)+2 : ℕ) : ℚ) * x)) := by
  have hy : 0 < A*(n+i)+e+t := by positivity
  have hb := base_pos (n+i) hy
  have hf : ((4*(n+i)+2 : ℕ) : ℚ) ≠ 0 := by positivity
  have hs : (-1:ℚ)^i * (-1:ℚ)^(n+i) = (-1:ℚ)^n := by
    rw [pow_add, mul_left_comm, ← mul_pow]
    simp
  rw [rawTransfer, Nat.cast_mul, readScale, readScale, signedBase, signedBase]
  field_simp
  linear_combination -((base n (A*n):ℚ) * (p:ℚ)^k * scale k * x) * hs

/-- The very same conversion applied to the right side yields a term in
the original short sum. -/
theorem piece_raw (A n e i t : ℕ) (s : ℚ) :
    (-1:ℚ)^i * rawTransfer A n e i t *
      ((coefficient A t (n+i) (A*(n+i)+e+t) : ℚ) * s) =
    s * ((-1:ℚ)^i * piece A n e (n+i) t) := by
  rw [rawTransfer, piece]
  ring

variable {p A n h e k : ℕ} [hp : Fact p.Prime]

/-- On the native signed scale the shorter sum is the common residue.
The prime can divide the auxiliary clearing integer. -/
theorem short_uncleared (ha : Uncrossed p A n h e) (hA : 0<A) (hn : 0<n)
    (hp' : 2<p) (hs : (A+1)*(n+h)+e < p*p) (hc : p≤n%p+(A*n)%p) (k : ℕ) :
    Agree p (readScale p k n (A*n) * (row k A e (n+h) - row k A e n))
      (seed k (A*n/p) (n/p+1) * short A n h e) := by
  have htel : row k A e (n+h) - row k A e n =
      ∑ i ∈ range h, ∑ t ∈ range (A+1), delta k A e (n+i) t := by
    simp only [sum_delta]
    simpa only [Nat.add_zero, ← add_assoc] using
      (sum_range_sub (fun i => row k A e (n+i)) h).symm
  rw [htel, short, mul_sum, mul_sum]
  refine Agree.sum fun i hi => ?_
  rw [column, mul_sum, mul_sum, mul_sum]
  refine Agree.sum fun t ht => ?_
  have hit := mem_range.mp hi
  have htt := Nat.le_of_lt_succ (mem_range.mp ht)
  have hx := native_delta (k := k) (by positivity) (ha.shared hc i hit t htt) (ha.small hs hc)
  have hu := (Good.minusOne (p := p)).pow i
  have hv := (ha.raw_unit hA hn hp' hs hc hit htt).refl
  rw [read_raw hA hn p k e i t, ← piece_raw]
  exact (hu.refl.mul hv).mul hx

/-- The multiplier that restores the unsigned power normalization is a
unit. This also certifies the denominator in the displayed congruence. -/
theorem Uncrossed.normalizer (ha : Uncrossed p A n h e) (hA : 0<A) (hn : 0<n)
    (hk : k+2<p) (hs : (A+1)*(n+h)+e < p*p) (hc : p≤n%p+(A*n)%p) :
    Good p ((-1:ℚ)^n * (p:ℚ)^(4+n.centralBinom.factorization p) /
      (scale k * ((base n (A*n):ℚ) / 2))) := by
  have h₁ := (ha.initial_part hA hn hs hc).div (Good.two (by omega))
  have h₂ := ((Good.minusOne (p:=p)).pow n).div ((scale_unit hk).mul h₁)
  have hb := base_pos n (Nat.mul_pos hA hn)
  have hsc := (scale_unit hk).ne
  have hp' := hp.out.pos
  convert h₂ using 1
  field_simp

/-- The paper's two-carry congruence before any clearing, with s=k+3
and Q equal to half the doubled grid. The four closed intervals,
initial carry and two size inequalities suffice. -/
theorem two_carry (ha : Uncrossed p A n h e) (hk : k+2<p)
    (hs : (A+1)*(n+h)+e < p*p) (hc : p≤n%p+(A*n)%p) :
    Agree p ((p:ℚ)^(k+4+n.centralBinom.factorization p) *
      (row k A e (n+h) - row k A e n))
      ((-1:ℚ)^n * (p:ℚ)^(4+n.centralBinom.factorization p) /
        (scale k * ((base n (A*n):ℚ) / 2)) * seed k (A*n/p) (n/p+1) * short A n h e) := by
  have h₀ := ha.left _ le_rfl (by rw [Nat.mul_add]; omega)
  have hy : 0<A*n := Nat.pos_of_ne_zero (fun h => h₀ (by rw [h]; exact dvd_zero p))
  have hA := Nat.pos_of_mul_pos_right hy
  have hn := Nat.pos_of_mul_pos_left hy
  have hu := ha.normalizer hA hn hk hs hc
  have hv := short_uncleared ha hA hn (by omega) hs hc k
  have he := hu.refl.mul hv
  rw [← mul_assoc,← mul_assoc] at he
  have hb := base_pos n hy
  have hsc := (scale_unit hk).ne
  have hm : (-1:ℚ)^n * (-1:ℚ)^n = 1 := by rw [← mul_pow]; simp
  have hh : (-1:ℚ)^n * (p:ℚ)^(4+n.centralBinom.factorization p) /
        (scale k * ((base n (A*n):ℚ) / 2)) * readScale p k n (A*n) =
        (p:ℚ)^(k+4+n.centralBinom.factorization p) := by
    rw [readScale,signedBase,add_assoc,pow_add]
    field_simp
    linear_combination ((p:ℚ)^k * (p:ℚ)^(4+n.centralBinom.factorization p)) * hm
  rw [hh] at he
  exact he

end OddZeta.SingleRow

#lint+ docBlameThm

