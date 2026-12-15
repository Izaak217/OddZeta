module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SearchPrimeBox
/-! # OddZeta.SearchPrimeClearing · v0.3.1 -/

@[expose] public section

namespace OddZeta.Search
open Finset Real

open Kernel Kernel.Den SingleRow

/-- Keeping the logarithm of the supporting-line parameter gives
the sharper short-interval bound for the appendix. -/
theorem cover_tangent (a d : ℕ) {t : ℝ} (ht : 0<t) :
    log (cover a d) ≤ (log (1+t)+7)*d+a/t := by
  have hb := Nat.choose_pos (show d ≤ a+d by omega)
  have hd := Nat.lcmUpto_pos d
  have hl : log ((1+t)/t) ≤ 1/t := by
    have h := log_le_sub_one_of_pos (show 0<(1+t)/t by positivity)
    exact h.trans_eq (by field_simp; ring)
  have hr := entropy_line d a ht
  rw [T] at hr
  rw [cover,Nat.cast_mul,log_mul (by positivity) (by positivity),div_eq_mul_one_div (a:ℝ)]
  linarith only [hr,lcm_cost d,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) a)]

/-- One short interval, with endpoints of order X and length at most
2L, costs at most 24 L (1 + log(X/L)). This includes empty intervals. -/
theorem cover_short {a d : ℕ} {X L : ℝ} (hL : 0<L) (hX : L≤X)
    (ha : (a:ℝ) ≤ 8*X) (hd : (d:ℝ)≤2*L) :
    log (cover a d) ≤ 24*L*(1+log (X/L)) := by
  have ht : 1≤X/L := (one_le_div hL).mpr hX
  have hp : 0<X/L := zero_lt_one.trans_le ht
  have h₁ := log_le_log (show 0<1+X/L by positivity) (show 1+X/L≤2*(X/L) by linarith)
  rw [log_mul (by norm_num) hp.ne'] at h₁
  have h₂ : (a:ℝ)/(X/L) ≤ 8*L := by
    rw [div_le_iff₀ hp,mul_assoc,mul_div_cancel₀ _ hL.ne']
    exact ha
  have h₃ := mul_le_mul_of_nonneg_right
    (show log (1+X/L)+7 ≤ log (X/L)+8 by linarith only [h₁,log_two_lt_d9])
    (Nat.cast_nonneg (α:=ℝ) d)
  have h₄ := log_nonneg ht
  linarith only [cover_tangent a d hp,h₂,h₃,
    mul_le_mul_of_nonneg_left hd (show 0≤log (X/L)+8 by positivity),
    mul_nonneg hL.le h₄]

/-- Logarithm of the true common denominator D with the precise
short-interval dependence on J+1. The inequality is finite. -/
theorem clearing_short {b : Box} {X n N : ℕ} (hb : b.Valid) (hi : b.Inside n N)
    (hx : n<2*X) (hu : N<3*n) (hs : b.span+1≤X) :
    log b.clearing ≤ 1057*((b.span:ℝ)+1)*(1+log (X/((b.span:ℝ)+1))) := by
  let d := 2*b.span
  let L := (b.span:ℝ)+1
  have hL : 0<L := by unfold L; positivity
  have hX : L≤X := by unfold L; exact_mod_cast hs
  have h₁ := cover_pos (b.left-1) d
  have h₂ := cover_pos b.lo d
  have h₃ := cover_pos (2*b.lo) d
  have h₄ := cover_pos (b.lo+b.left) d
  have hpos : 0 < boxCover b := mul_pos (mul_pos (mul_pos h₁ h₂) h₃) h₄
  have hc := Box.common_pos hb
  have h := log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr hc)
    (Nat.cast_le.mpr (Nat.le_of_dvd hpos (boxCover_dvd hb)))
  change log (b.common:ℝ) ≤ log ((cover (b.left-1) d * cover b.lo d * cover (2*b.lo) d *
    cover (b.lo+b.left) d:ℕ):ℝ) at h
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at h
  have h' (a : ℕ) (ha : a ≤ 8*X) : log (cover a d) ≤ 24*L*(1+log (X/L)) :=
    cover_short hL hX (by exact_mod_cast ha)
      (by unfold d L; exact_mod_cast (show 2*b.span ≤ 2*(b.span+1) by omega))
  obtain ⟨hlo,_,hleft,_⟩ := hi
  have he := h.trans (add_le_add (add_le_add (add_le_add (h' (b.left-1) (by omega))
    (h' b.lo (by omega))) (h' (2*b.lo) (by omega))) (h' (b.lo+b.left) (by omega)))
  have ht := log_nonneg ((one_le_div hL).mpr hX)
  rw [Box.clearing,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
    log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_add,
    Nat.cast_one,Nat.cast_ofNat,Nat.cast_ofNat]
  change L*log 2+11*log b.common ≤ 1057*L*(1+log (X/L))
  linarith only [he,mul_nonneg hL.le ht,mul_le_mul_of_nonneg_left
    (show log 2≤1 by linarith [log_two_lt_d9]) hL.le]

end OddZeta.Search

#lint+ docBlameThm

