module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowSmooth
/-! # OddZeta.SingleRowVertical · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den PowerSeries

/-- The actual difference in the order at an arbitrary Taylor degree. -/
noncomputable def dOrder (k u q : ℕ) : ℚ := R k u q - R k u (q-1)

/-- Exact normalization of a positive order difference. -/
theorem dOrder_eq (k u : ℕ) {q : ℕ} (hq : 0 < q) :
    dOrder k u q = -coeff k (stepSeries u q) / (scale k * q * Z q) := by
  rw [dOrder,eq_div_iff (mul_ne_zero (mul_ne_zero (scale_pos k).ne'
    (Nat.cast_ne_zero.mpr hq.ne')) (Z_ne q)),mul_comm]
  exact step_order k u hq

/-- The order differences plus the harmonic initial value recover the actual row. -/
theorem order_sum (k u n : ℕ) :
    R k (u+1) n = H (k+3) u + ∑ j ∈ range n, dOrder k (u+1) (j+1) := by
  induction n with
  | zero => simp [R,edge,correction]
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc, ← ih, dOrder, Nat.add_sub_cancel]
    ring

variable {p m q l : ℕ} [hp : Fact p.Prime]

/-- Harmonic descent for every positive exponent. -/
theorem scaled_harmonic {s : ℕ} (h : 0 < s) (hs : m < p) :
    Agree p ((p : ℚ)^s * H s (p*m)) (H s m) := by
  let f := fun j : ℕ => ((p : ℚ) / j)^s
  let g := fun j : ℕ => ((1 : ℚ) / j)^s
  have hc : Cut p 1 (p*m) 0 m := by simpa using initial_cut p m 0 hp.out.pos
  have hh : Agree p (∑ j ∈ range (p*m), f (j+1)) (∑ i ∈ range m, g (i+1)) := by
    apply descend_sum hc f g
    · intro q _ _ hq
      simpa only [zero_pow h.ne'] using (ratio_zero hq).pow s
    · intro j hj hle
      unfold f g
      rw [Nat.cast_mul, div_mul_eq_div_div, div_self (Nat.cast_ne_zero.mpr hp.out.ne_zero)]
      exact (Agree.one.div (Good.small hj (by omega : j < p)).refl
        (Good.small hj (by omega))).pow _
  simpa only [H, mul_sum, f, g, div_pow, one_pow, Nat.cast_add, Nat.cast_one, mul_one_div]
    using hh

/-- Nonmultiples of p disappear after the exact order scaling. -/
theorem order_zero {k : ℕ} (h : 2 < p) (hk : Good p (scale k)) (hq : 0 < q)
    (hnd : ¬p ∣ q) (hs : p*m+q < p*p) (ht : 2*q < p*p) :
    Agree p ((p : ℚ)^(k+3) * dOrder k (p*m+1) q) 0 := by
  have h4 := step_integral hq hnd hs k
  have hz := inv_Z_integral h ht
  have hd := hk.mul (Good.nat hnd)
  have hw := (((h4.neg.mul hz).div hd.refl hd).kill_pow (by decide : 0 < 2))
  rw [coeff_rescale] at hw
  rw [dOrder_eq _ _ hq,pow_add]
  convert hw using 1
  ring

/-- A multiple order reduces to its quotient, using exactly the second
power from the scaled quadratic certificate. -/
theorem order_reduce {k : ℕ} (h : 2 < p) (hk : Good p (scale k))
    (hl : 0 < l) (hs : m+l < p) (hlp : 2*l < p) :
    Agree p ((p : ℚ)^(k+3) * dOrder k (p*m+1) (p*l)) (dOrder k (m+1) l) := by
  have h4 := step_reduce hl hs k
  rw [coeff_C_mul, coeff_rescale] at h4
  have hg := hk.mul (Good.small hl (by omega : l < p))
  have hw := h4.neg.div (hg.refl.mul (Z_scale h l)) (hg.mul (Z_small h hlp))
  rw [dOrder_eq _ _ (Nat.mul_pos hp.out.pos hl), dOrder_eq _ _ hl, Nat.cast_mul,pow_add]
  convert hw using 1
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hl' : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  have hz := Z_ne (p*l)
  have hs' := (scale_pos k).ne'
  field_simp

end OddZeta.SingleRow

#lint+ docBlameThm

