module

import Batteries.Tactic.Lint
public import OddZeta.BlockDigits
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchEuclid · v0.3.1

An executable Euclidean algorithm for the weighted reconstruction box.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

/-- Nonzero Euclidean remainders strictly decrease in absolute value. -/
theorem remainder_lt (a : ℤ) {b : ℤ} (hb : 0 < b) : (a % b).natAbs < b.natAbs := by
  rw [← Int.ofNat_lt, Int.natAbs_of_nonneg (Int.emod_nonneg a hb.ne'),
    Int.natAbs_of_nonneg hb.le]
  exact Int.emod_lt_of_pos a hb

/-- Stop at the first remainder whose square is at most the product of
the modulus and the height parameter. Return its multiplier and remainder. -/
def descend (M H a b u v : ℤ) : ℤ × ℤ :=
  if _h : 0 < b ∧ M*H < b^2 then
    descend M H b (a % b) v (u - a/b * v)
  else (v,b)
termination_by b.natAbs
decreasing_by exact remainder_lt a (by omega)

/-- Selected remainder algorithm with input residue reduced modulo M. -/
def euclid (M H r : ℤ) : ℤ × ℤ := descend M H M (r % M) 0 1

/-- The alternating signs and determinant give the bound on a multiplier. -/
theorem multiplier_bound {M H a b u v : ℤ} (hM : 0 < M) (ha : 0 < a) (hb : 0 ≤ b)
    (ht : M*H < a^2) (hs : u*v ≤ 0) (hv : v ≠ 0)
    (hd : (a*v-b*u)^2 = M^2) : v^2 * H < M := by
  have hab : 0 ≤ a * b := mul_nonneg ha.le hb
  have hh : v^2 * a^2 ≤ M^2 := by
    rw [← hd]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos hab hs, sq_nonneg (b*u)]
  apply (mul_lt_mul_iff_right₀ hM).mp
  calc
    M * (v^2 * H) = v^2 * (M*H) := by ring
    _ < v^2 * a^2 := mul_lt_mul_of_pos_left ht (sq_pos_of_ne_zero hv)
    _ ≤ M^2 := hh
    _ = M * M := by ring

/-- The two consecutive Euclidean vectors preserve the lattice and alternate
signs. Termination produces both required weighted bounds. -/
theorem descend_spec {M H r : ℤ} (hM : 0 < M) (hH : 0 < H)
    (a b u v : ℤ) (ha : b < a) (hb : 0 ≤ b) (ht : M*H < a^2)
    (hs : u*v ≤ 0) (hv : v ≠ 0) (hd : (a*v-b*u)^2 = M^2)
    (hu : M ∣ u*r-a) (hw : M ∣ v*r-b) :
    let t := descend M H a b u v
    t.1 ≠ 0 ∧ M ∣ t.1*r-t.2 ∧ t.1^2 * H < M ∧ t.2^2 ≤ M*H := by
  rw [descend]
  split
  next h =>
    have hm := Int.emod_add_mul_ediv a b
    have hr := Int.emod_lt_of_pos a h.1
    have hq : 0 < a / b := by
      by_contra! hx
      linarith only [hm, hr, ha, mul_nonpos_of_nonneg_of_nonpos hb hx]
    have hv' : v * (u-a/b*v) < 0 := by
      nlinarith only [hs, mul_pos hq (sq_pos_of_ne_zero hv)]
    refine descend_spec hM hH b (a % b) v (u-a/b*v) hr
      (Int.emod_nonneg a h.1.ne') h.2 hv'.le (right_ne_zero_of_mul (ne_of_lt hv')) ?_ hw ?_
    · have he : b * (u - a / b * v) - a % b * v = -(a*v-b*u) := by
        linear_combination -v * hm
      rw [he, neg_sq, hd]
    · convert dvd_sub hu (dvd_mul_of_dvd_right hw (a / b)) using 1
      linear_combination -hm
  next h =>
    refine ⟨hv, hw, multiplier_bound hM (hb.trans_lt ha) hb ht hs hv hd, ?_⟩
    by_cases he : b = 0
    · change b^2 ≤ M*H
      rw [he, zero_pow (by decide : 2 ≠ 0)]
      exact (mul_pos hM hH).le
    · exact le_of_not_gt (fun h' => h ⟨lt_of_le_of_ne hb (Ne.symm he), h'⟩)
termination_by b.natAbs
decreasing_by exact remainder_lt a (by omega)

/-- Unconditional output specification for the selected Euclidean remainder. -/
theorem euclid_spec {M H : ℤ} (hH : 0 < H) (hlt : H < M) (r : ℤ) :
    let t := euclid M H r
    t.1 ≠ 0 ∧ M ∣ t.1*r-t.2 ∧ t.1^2 * H < M ∧ t.2^2 ≤ M*H := by
  have hM := hH.trans hlt
  refine descend_spec hM hH M (r % M) 0 1 (Int.emod_lt_of_pos _ hM)
    (Int.emod_nonneg _ hM.ne') ?_ (by norm_num) one_ne_zero (by ring) ?_ ?_
  · rw [sq]
    exact mul_lt_mul_of_pos_left hlt hM
  · simp
  · refine ⟨r / M, ?_⟩
    linear_combination -(Int.emod_add_mul_ediv r M)

end OddZeta.Search

#lint+ docBlameThm
