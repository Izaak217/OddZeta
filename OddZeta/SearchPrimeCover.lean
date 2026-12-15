module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SearchPrimeEntropy
public import OddZeta.SearchBox
/-! # OddZeta.SearchPrimeCover · v0.3.1 -/

@[expose] public section

namespace OddZeta.Search
open Finset Real

open Kernel Kernel.Den SingleRow

/-- Supporting-line bound for an interval common multiple. The free
parameter t trades the span against the absolute height of the interval. -/
theorem cover_line (a d : ℕ) {t : ℝ} (ht : 0<t) :
    log (cover a d) ≤ (t+8)*d+a/t := by
  have hb := Nat.choose_pos (show d ≤ a+d by omega)
  have hd := Nat.lcmUpto_pos d
  have hl : log ((1+t)/t) ≤ 1/t := by
    have h := log_le_sub_one_of_pos (show 0<(1+t)/t by positivity)
    exact h.trans_eq (by field_simp; ring)
  have hr := entropy_line d a ht
  rw [T] at hr
  rw [cover,Nat.cast_mul,log_mul (by positivity) (by positivity)]
  have h1 := log_le_self (by positivity : 0≤1+t)
  have h2 := lcm_cost d
  rw [div_eq_mul_one_div (a:ℝ)]
  linarith only [hr,h2,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) a),
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) d)]

/-- Product of four short common multiples covering the exact strips
used in the denominator D. -/
def boxCover (b : Box) : ℕ :=
  let d := 2*b.span
  cover (b.left-1) d * cover b.lo d * cover (2*b.lo) d * cover (b.lo+b.left) d

/-- The four interval common multiples cover the true lcm even when
one or more of the intervals are empty. -/
theorem boxCover_dvd {b : Box} (hb : b.Valid) : b.common ∣ boxCover b := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hb
  apply Finset.lcm_dvd
  intro i hi
  rw [Box.strips,mem_union,mem_union,mem_union,mem_Ico,mem_Ioc,mem_Ioc,mem_Ioc] at hi
  dsimp only [id,boxCover]
  rcases hi with ((h | h) | h) | h
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (interval_dvd (by omega) (by unfold Box.span; omega)) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (interval_dvd h.1 (by unfold Box.span; omega)) _) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (interval_dvd h.1 (by unfold Box.span; omega)) _) _
  · exact dvd_mul_of_dvd_right (interval_dvd h.1 (by unfold Box.span; omega)) _

/-- Uniform upper bound on the common strip denominator. -/
theorem common_line {b : Box} {n N : ℕ} (hb : b.Valid) (hi : b.Inside n N)
    (hu : N<3*n) {t : ℝ} (ht : 0<t) :
    log b.common ≤ 8*(t+8)*b.span + 16*n/t := by
  let d := 2*b.span
  have h₁ := cover_pos (b.left-1) d
  have h₂ := cover_pos b.lo d
  have h₃ := cover_pos (2*b.lo) d
  have h₄ := cover_pos (b.lo+b.left) d
  have hpos : 0 < boxCover b :=
    mul_pos (mul_pos (mul_pos h₁ h₂) h₃) h₄
  refine (log_le_log (Nat.cast_pos.mpr (Box.common_pos hb))
    (Nat.cast_le.mpr (Nat.le_of_dvd hpos (boxCover_dvd hb)))).trans ?_
  change log ((cover (b.left-1) d * cover b.lo d * cover (2*b.lo) d *
    cover (b.lo+b.left) d:ℕ):ℝ) ≤ _
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  have h (a : ℕ) (ha : a≤4*n) : log (cover a d) ≤ (t+8)*d+4*n/t :=
    (cover_line a d ht).trans (add_le_add_right
      (div_le_div_of_nonneg_right (by exact_mod_cast ha) ht.le) _)
  obtain ⟨hlo,_,hleft,_⟩ := hi
  have he : (d:ℝ)=2*b.span := by exact_mod_cast (rfl : d=2*b.span)
  have hx := add_le_add (add_le_add (add_le_add (h (b.left-1) (by omega))
    (h b.lo (by omega))) (h (2*b.lo) (by omega))) (h (b.lo+b.left) (by omega))
  rw [he] at hx
  exact hx.trans_eq (by ring)

end OddZeta.Search

#lint+ docBlameThm

