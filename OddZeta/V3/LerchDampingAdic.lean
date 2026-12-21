module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingPlace
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Normalized valuations of differences of roots of unity · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

variable {p n : ℕ} {x y : ℂ}

/-- A real-valued additive valuation away from zero, with v(p) = 1. Its value
at zero is immaterial. The domain may be extended from the algebraic numbers. -/
structure Adic (p : ℕ) where
  /-- The underlying odd prime. -/
  prime : p.Prime
  /-- Exclusion of residue characteristic two. -/
  odd : Odd p
  /-- A normalized finite value at each nonzero argument. -/
  v : ℂ → ℝ
  /-- The restriction to nonzero natural numbers. -/
  natural : ∀ n : ℕ, 0 < n → v n = n.factorization p
  /-- Products map to sums. -/
  mul : ∀ {x y : ℂ}, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y
  /-- Ultrametric inequality for differences. -/
  sub : ∀ {x y : ℂ}, x ≠ 0 → y ≠ 0 → x ≠ y → min (v x) (v y) ≤ v (x - y)

namespace Adic

variable (D : Adic p)

/-- The valuation of one. -/
theorem one : D.v 1 = 0 := by
  have h := D.mul one_ne_zero one_ne_zero
  rw [one_mul] at h
  linarith

/-- The valuation of a nonzero power. -/
theorem pow (hx : x ≠ 0) (n : ℕ) : D.v (x ^ n) = n * D.v x := by
  induction n with
  | zero => rw [pow_zero, D.one, Nat.cast_zero, zero_mul]
  | succ n ih =>
    rw [pow_succ, D.mul (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

/-- Roots of unity have zero valuation. -/
theorem root (hn : 0 < n) (hx : x ^ n = 1) : D.v x = 0 := by
  have hx' : x ≠ 0 := by
    intro h
    rw [h, zero_pow hn.ne'] at hx
    exact zero_ne_one hx
  have ht := D.pow hx' n
  rw [hx, D.one] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

/-- Negation does not alter the valuation. -/
theorem neg (x : ℂ) : D.v (-x) = D.v x := by
  by_cases h : x = 0
  · rw [h, neg_zero]
  rw [← neg_one_mul, D.mul (neg_ne_zero.mpr one_ne_zero) h,
    D.root (by decide : 0 < 2) (by norm_num : (-1 : ℂ) ^ 2 = 1), zero_add]

/-- Valuation of a finite product of nonzero elements. -/
theorem prod {I : Type*} (s : Finset I) (f : I → ℂ) (hf : ∀ i ∈ s, f i ≠ 0) :
    D.v (∏ i ∈ s, f i) = ∑ i ∈ s, D.v (f i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, sum_empty, D.one]
  | @insert a s ha ih =>
    have h (i) (hi : i ∈ s) := hf i (mem_insert_of_mem hi)
    rw [prod_insert ha, sum_insert ha, D.mul (hf a (mem_insert_self _ _)) (prod_ne_zero_iff.mpr h),
      ih h]

/-- The three sides of the ultrametric triangle with vertices 1, x and xy
when x is a unit. -/
theorem triangle (hx : x ≠ 0) (hu : D.v x = 0)
    (h1 : x ≠ 1) (h2 : y ≠ 1) (h3 : x * y ≠ 1) :
    min (D.v (1 - x)) (D.v (1 - x * y)) ≤ D.v (1 - y) ∧
    min (D.v (1 - x)) (D.v (1 - y)) ≤ D.v (1 - x * y) ∧
    min (D.v (1 - x * y)) (D.v (1 - y)) ≤ D.v (1 - x) := by
  let a := 1 - x
  let b := 1 - x * y
  have ha : a ≠ 0 := sub_ne_zero.mpr h1.symm
  have hb : b ≠ 0 := sub_ne_zero.mpr h3.symm
  have hc : b - a = x * (1 - y) := by dsimp [a, b]; ring
  have hn : b - a ≠ 0 := by rw [hc]; exact mul_ne_zero hx (sub_ne_zero.mpr h2.symm)
  have he : D.v (b - a) = D.v (1 - y) := by
    rw [hc, D.mul hx (sub_ne_zero.mpr h2.symm), hu, zero_add]
  have h := D.sub hb ha (sub_ne_zero.mp hn)
  have h' := D.sub ha (neg_ne_zero.mpr hn) (by
    intro h
    apply hb
    linear_combination h)
  have h'' := D.sub hb hn (by
    intro h
    apply ha
    linear_combination h)
  rw [min_comm, he] at h
  rw [D.neg, he, sub_neg_eq_add, add_sub_cancel] at h'
  rw [he, sub_sub_cancel] at h''
  exact ⟨h, h', h''⟩

/-- A power of a primitive root no farther from one than the root itself,
as long as the power is still nonidentity. -/
theorem power_distance (hn : 0 < n) (hx : IsPrimitiveRoot x n)
    {j : ℕ} (hj : 0 < j) (hjn : j < n) : D.v (1 - x) ≤ D.v (1 - x ^ j) := by
  induction j, hj using Nat.le_induction with
  | base => rw [pow_one]
  | succ k hk ih =>
    have h0 : x ≠ 0 := by
      intro h
      have ht := hx.pow_eq_one
      rw [h, zero_pow hn.ne'] at ht
      exact zero_ne_one ht
    have ht := (D.triangle (pow_ne_zero k h0)
      (by rw [D.pow h0, D.root hn hx.pow_eq_one, mul_zero])
      (hx.pow_ne_one_of_pos_of_lt (by omega) (by omega))
      (hx.ne_one (by omega)) (by
        rw [← pow_succ]
        exact hx.pow_ne_one_of_pos_of_lt (by omega) hjn)).2.1
    rwa [min_eq_right (ih (by omega)), ← pow_succ] at ht

include D in
/-- For odd p the p-adic exponent of n+1 is bounded by half of n. -/
theorem factorization_half (n : ℕ) : 2 * (n + 1).factorization p ≤ n := by
  have hp : 3 ≤ p := by
    have ht := D.prime.two_le
    obtain ⟨k, hk⟩ := D.odd
    omega
  have he (j : ℕ) : 2 * j + 1 ≤ p ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      nlinarith
  have hu : p ^ (n + 1).factorization p ≤ n + 1 :=
    Nat.le_of_dvd (Nat.succ_pos _) (Nat.ordProj_dvd _ _)
  exact Nat.le_of_succ_le_succ ((he _).trans hu)

/-- Valuation of the derivative product at one, in powers of a primitive root. -/
theorem derivative (hx : IsPrimitiveRoot x (n + 1)) :
    (∑ j ∈ range n, D.v (1 - x ^ (j + 1))) = ((n + 1).factorization p : ℝ) := by
  rw [← D.prod _ (fun j => 1 - x ^ (j + 1)) (by
    intro j hj
    apply sub_ne_zero.mpr
    exact (hx.pow_ne_one_of_pos_of_lt (by omega) (by have := mem_range.mp hj; omega)).symm),
    hx.prod_one_sub_pow_eq_order, ← Nat.cast_add_one, D.natural _ (Nat.succ_pos n)]

/-- The nonidentity differences have valuation below one. This only uses
the derivative identity at the exact order of the root and the oddness of p. -/
theorem small (hn : 0 < n) (hx : x ^ n = 1) (h1 : x ≠ 1) : D.v (1 - x) < 1 := by
  have ho : 0 < orderOf x := Nat.pos_of_dvd_of_pos (orderOf_dvd_of_pow_eq_one hx) hn
  have ho' : orderOf x ≠ 1 := fun h => h1 (orderOf_eq_one_iff.mp h)
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero ho.ne'
  have hr' : 0 < r := by omega
  have hp : IsPrimitiveRoot x (r + 1) := by
    rw [← Nat.succ_eq_add_one, ← hr]
    exact IsPrimitiveRoot.orderOf x
  have ha := D.derivative hp
  have hs : (r : ℝ) * D.v (1 - x) ≤ ((r + 1).factorization p : ℝ) := by
    rw [← ha]
    conv_lhs => rw [← nsmul_eq_mul, ← card_range r, ← sum_const]
    exact sum_le_sum fun j hj => D.power_distance (Nat.succ_pos r) hp
      (Nat.succ_pos _) (Nat.succ_lt_succ (mem_range.mp hj))
  have ht : 2 * ((r + 1).factorization p : ℝ) ≤ r := by exact_mod_cast D.factorization_half r
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr'
  exact lt_of_mul_lt_mul_left (by linarith : (r : ℝ) * D.v (1 - x) < r * 1) hr0.le

end Adic


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
