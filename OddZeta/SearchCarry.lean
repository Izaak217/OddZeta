module

import Batteries.Tactic.Lint
public import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchCarry · v0.3.1

A single strip lcm controls both the usual and the shifted factorial quotients.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

/-- Each prime-power layer of (x+y+s)!/(x!y!) contributes zero or one
when s is zero or one. -/
theorem carry_bound {q s : ℕ} (hq : 0 < q) (hs : s ≤ 1) (x y : ℕ) :
    x/q + y/q ≤ (x+y+s)/q ∧ (x+y+s)/q ≤ x/q + y/q + 1 := by
  constructor
  · rw [Nat.le_div_iff_mul_le hq, add_mul]
    exact (Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)).trans
      (Nat.le_add_right _ _)
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hq]
    nlinarith only [Nat.div_add_mod x q, Nat.div_add_mod y q, Nat.mod_lt x hq,
      Nat.mod_lt y hq, hs]

/-- A gain at a layer forces an actual multiple in the upper-sum strip. -/
theorem carry_layer {q s a b x y D : ℕ} (hq : 0 < q) (hs : s ≤ 1) (ha : a ≤ x)
    (hb : b ≤ y) (hc : ∀ j, a+b+s < j → j ≤ x+y+s → j ∣ D) :
    (x+y+s)/q + (a/q + b/q) ≤ (a+b+s)/q + (x/q + y/q) + if q ∣ D then 1 else 0 := by
  split
  · have h := (carry_bound hq hs x y).2
    have k := (carry_bound hq hs a b).1
    omega
  next h =>
    have hh : (x+y+s)/q ≤ (a+b+s)/q := by
      by_contra! he
      rw [Nat.div_lt_iff_lt_mul hq] at he
      exact h ((dvd_mul_left _ _).trans (hc _ he (Nat.div_mul_le_self _ _)))
    have hx := Nat.div_le_div_right (c := q) ha
    have hy := Nat.div_le_div_right (c := q) hb
    omega

/-- Compare factorial quotients at two corners by summing the layer inequality. -/
theorem carry_compare {p s a b x y D : ℕ} (hp : Nat.Prime p) (hs : s ≤ 1)
    (ha : a ≤ x) (hb : b ≤ y) (hD : 0 < D)
    (hc : ∀ j, a+b+s < j → j ≤ x+y+s → j ∣ D) :
    (x+y+s).factorial.factorization p + (a.factorial.factorization p +
      b.factorial.factorization p) ≤
    (a+b+s).factorial.factorization p + (x.factorial.factorization p +
      y.factorial.factorization p) + D.factorization p := by
  let m := x+y+s+D
  let k := Nat.log p m + 1
  have hk (i : ℕ) (hi : i ≤ m) : Nat.log p i < k :=
    Nat.lt_succ_of_le (Nat.log_mono_right hi)
  have hd : D < p^k := (show D ≤ m by unfold m; omega).trans_lt
    (Nat.lt_pow_succ_log_self hp.one_lt m)
  have ht := sum_le_sum (s := Ico 1 k) (fun i _ =>
    carry_layer (pow_pos hp.pos i) hs ha hb hc)
  simp only [sum_add_distrib, sum_boole] at ht
  rw [Nat.factorization_eq_card_pow_dvd_of_lt hp hD hd]
  simp only [Nat.factorization_factorial hp (hk _ (show x+y+s ≤ m by unfold m; omega)),
    Nat.factorization_factorial hp (hk _ (show a+b+s ≤ m by unfold m; omega)),
    Nat.factorization_factorial hp (hk _ (show x ≤ m by unfold m; omega)),
    Nat.factorization_factorial hp (hk _ (show y ≤ m by unfold m; omega)),
    Nat.factorization_factorial hp (hk _ (show a ≤ m by unfold m; omega)),
    Nat.factorization_factorial hp (hk _ (show b ≤ m by unfold m; omega))]
  exact ht

/-- Divisibility form for factorial ratios with a common larger-endpoint lcm. -/
theorem carry_dvd {s a b x y D E F : ℕ} (hs : s ≤ 1) (ha : a ≤ x) (hb : b ≤ y)
    (hD : 0 < D) (hc : ∀ j, a+b+s < j → j ≤ x+y+s → j ∣ D)
    (hE : E * (a.factorial*b.factorial) = (a+b+s).factorial)
    (hF : F * (x.factorial*y.factorial) = (x+y+s).factorial) : F ∣ D*E := by
  have hu : E ≠ 0 := left_ne_zero_of_mul (hE ▸ Nat.factorial_ne_zero _)
  have hv : F ≠ 0 := left_ne_zero_of_mul (hF ▸ Nat.factorial_ne_zero _)
  apply (Nat.factorization_prime_le_iff_dvd hv (mul_ne_zero hD.ne' hu)).mp
  intro p hp
  have ht := carry_compare hp hs ha hb hD hc
  rw [← hE, ← hF, Nat.factorization_mul hu (by positivity), Nat.factorization_mul hv (by positivity),
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)] at ht
  rw [Nat.factorization_mul hD.ne' hu]
  simp only [Finsupp.add_apply] at ht ⊢
  omega

/-- Apply the unshifted formula to ordinary binomial coefficients. -/
theorem choose_dvd {a b x y D : ℕ} (ha : a ≤ x) (hb : b ≤ y) (hD : 0 < D)
    (hc : ∀ j, a+b < j → j ≤ x+y → j ∣ D) :
    (x+y).choose x ∣ D * (a+b).choose a := by
  apply carry_dvd (s := 0) (by decide) ha hb hD hc
  · simpa only [Nat.add_sub_cancel_left, mul_assoc, Nat.add_zero] using
      Nat.choose_mul_factorial_mul_factorial (by omega : a ≤ a+b)
  · simpa only [Nat.add_sub_cancel_left, mul_assoc, Nat.add_zero] using
      Nat.choose_mul_factorial_mul_factorial (by omega : x ≤ x+y)

/-- The missing endpoint changes the layer parameter from zero to one. -/
theorem shifted_factorial (a b : ℕ) : (b+1)*(a+(b+1)).choose a *
    (a.factorial*b.factorial) = (a+b+1).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (by omega : a ≤ a+(b+1))
  rw [Nat.add_sub_cancel_left, Nat.factorial_succ] at h
  rw [Nat.add_assoc, ← h]
  ring

/-- The initial pole and the binomial together cost only one strip lcm. -/
theorem shifted_dvd {a b x y D : ℕ} (ha : a ≤ x) (hb : b ≤ y) (hb' : 0 < b)
    (hD : 0 < D) (hc : ∀ j, a+b < j → j ≤ x+y → j ∣ D) :
    y * (x+y).choose x ∣ D * (b * (a+b).choose a) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb'.ne'
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
  apply carry_dvd (s := 1) (by decide) ha (by omega : b ≤ y) hD _ (shifted_factorial a b)
    (shifted_factorial x y)
  exact fun j hl hr => hc j (by omega) (by omega)

end OddZeta.Search

#lint+ docBlameThm
