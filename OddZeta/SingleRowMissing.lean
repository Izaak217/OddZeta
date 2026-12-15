module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowTransfer

/-! # OddZeta.SingleRowMissing · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den

/-- A test on a single actual row. The first condition is the scaled zero
digit. The second keeps the shorter coefficient away from its numerator
primes. It is required only on the retained prime set. -/
structure Missing (p k A e n : ℕ) : Prop where
  /-- The normalization at two may be discarded. -/
  prime : p.Prime
  /-- The prime is odd. -/
  large : 2 < p
  /-- The actual row vanishes on its own signed scale. -/
  zero : Agree p (readScale p k n (A*n) * row k A e n) 0
  /-- The shorter band has nonzero leading coefficient. -/
  pool : ∃ ℓ b, Cut p (A*n) (n+1) ℓ b ∧ ℓ+b < p ∧ Good p (seed k ℓ b)

/-- Starting with the manuscript's missing digit at exponent k+d gives
a zero on the native scale whenever p^d divides twice the grid denominator. -/
theorem missing_scale {p k A e n d : ℕ} [Fact p.Prime] (hp : 2 < p)
    (hd : p^d ∣ base n (A*n)) (hz : Agree p ((p:ℚ)^(k+d) * row k A e n) 0) :
    Agree p (readScale p k n (A*n) * row k A e n) 0 := by
  obtain ⟨v,hv⟩ := hd
  have h := (((Good.minusOne (p := p)).pow n).refl.mul (Agree.nat v)).div
    (Good.two hp).refl (Good.two hp)
  have he := (h.mul (Agree.nat (orderScale k))).mul hz
  rw [mul_zero, scale_eq] at he
  rw [readScale, signedBase, hv, Nat.cast_mul, Nat.cast_pow]
  convert he using 1
  rw [pow_add]
  ring

/-- A crossing is the only obstruction to reusing the initial cut through
the whole order interval. Crossing primes already divide the frame. -/
theorem shared_of_not_dvd {p A n h e ℓ b : ℕ}
    (hc : Cut p (A*n) (n+1) ℓ b) (hp : ¬p ∣ frame A n (span A h e)) :
    SharedCut p A n h e ℓ b := by
  intro i hi t ht
  have hb : A*i + t ≤ A*h := by
    have h1 := Nat.mul_le_mul_left A hi
    rw [Nat.mul_succ] at h1
    omega
  have hlo : A*n ≤ A*(n+i)+e+t := by rw [Nat.mul_add]; omega
  have hhi : A*(n+i)+e+t+i ≤ A*n + span A h e := by
    rw [Nat.mul_add A, span, Nat.add_mul, one_mul]
    omega
  obtain ⟨hl,hs,hr,hu⟩ := hc
  refine ⟨by omega, ?_, by omega, ?_⟩
  · by_contra! h
    exact hp (crossing_dvd (x:=A*n) (Or.inr (Or.inr (Or.inl rfl)))
      hs (by omega) (dvd_mul_right _ _))
  · by_contra! h
    exact hp (crossing_dvd (x:=n+A*n) (j:=p*(ℓ+b+1)) (Or.inr (Or.inr (Or.inr rfl)))
      (by omega) (by omega) (dvd_mul_right _ _))

/-- A row at the later endpoint can also be read on the initial cleared
scale. This does not assume that the two central carries coincide. -/
theorem later_zero {p k A e n h : ℕ} [Fact p.Prime] (hA : 0 < A)
    (hz : Missing p k A e (n+h)) :
    Agree p ((clearing A n h e : ℚ) * readScale p k n (A*n) * row k A e (n+h)) 0 := by
  obtain ⟨d,hd⟩ := endpoint_dvd hA n h e
  have ht := (((Good.minusOne (p := p)).pow h).refl.mul (Agree.nat d)).mul hz.zero
  have hs : (-1:ℚ)^h * (-1:ℚ)^(n+h) = (-1:ℚ)^n := by
    rw [pow_add, mul_left_comm, ← mul_pow]
    simp
  have he := congrArg (Nat.cast : ℕ → ℚ) hd
  rw [Nat.cast_mul, Nat.cast_mul] at he
  rw [mul_zero] at ht
  convert ht using 1
  unfold readScale signedBase
  calc
    _ = (-1:ℚ)^n * ((clearing A n h e : ℚ) * base n (A*n)) *
        ((p:ℚ)^k * scale k * row k A e (n+h)) / 2 := by ring
    _ = _ := by rw [← hs, he]; ring

/-- An integral residue zero is equivalent to ordinary divisibility. -/
theorem divides_of_agree {p w : ℕ} [Fact p.Prime] (hz : Agree p w 0) : p ∣ w := by
  obtain ⟨v,hv,h0⟩ := hz
  exact (ZMod.natCast_eq_zero_iff w p).mp ((Red.nat w).unique hv |>.trans (h0.unique Red.zero))

/-- A common missing prime divides either the clearing or the positive
integer obtained from the short sum. No pairwise-overlap bound is assumed. -/
theorem missing_dvd {p k A e n h w : ℕ} (hA : 0 < A) (hn : 0 < n)
    (hu : Missing p k A e n) (hv : Missing p k A e (n+h))
    (hw : (w:ℚ) = clearing A n h e * short A n h e) :
    p ∣ clearing A n h e * w := by
  let _ : Fact p.Prime := ⟨hu.prime⟩
  by_cases hx : p ∣ frame A n (span A h e)
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hx (by decide : 10 ≠ 0)) _) _
  obtain ⟨ℓ,b,hc,hs,hg⟩ := hu.pool
  have hd := short_congruence hA hn (shared_of_not_dvd hc hx) hs k
  have ha := (Agree.nat (p:=p) (clearing A n h e)).mul hu.zero
  rw [← mul_assoc, mul_zero] at ha
  have hz := (later_zero hA hv).sub ha
  rw [← mul_sub, sub_zero] at hz
  have hm := hg.inv.refl.mul (hd.symm.trans hz)
  rw [mul_zero, mul_comm (clearing A n h e : ℚ), mul_assoc,
    inv_mul_cancel_left₀ hg.ne, ← hw] at hm
  exact dvd_mul_of_dvd_right (divides_of_agree hm) _

end OddZeta.SingleRow

#lint+ docBlameThm

