module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowCount
public import Mathlib.Data.Nat.Choose.Bounds

/-! # OddZeta.SingleRowBinomial · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

/-- A common multiple for every integer in (a,a+b]. -/
def cover (a b : ℕ) : ℕ := (a+b).choose b * b.lcmUpto

/-- The common multiple is positive even at a zero-length interval. -/
theorem cover_pos (a b : ℕ) : 0 < cover a b :=
  mul_pos (Nat.choose_pos (by omega)) (Nat.lcmUpto_pos _)

/-- Divisibility for the interval lcm, using two choices of nested subsets.
This proof does not use an asymptotic prime estimate. -/
theorem interval_dvd {a b j : ℕ} (hl : a < j) (hu : j ≤ a+b) :
    j ∣ cover a b := by
  let t := j-a
  have ht : t ≤ b := by unfold t; omega
  have ht0 : 0 < t := by unfold t; omega
  have hid : (a+b).choose b * b.choose t = (a+b).choose (b-t) * j.choose t := by
    rw [← Nat.choose_symm ht, Nat.choose_mul (by omega : b-t ≤ b),
      show a+b-(b-t) = j by unfold t; omega, show b-(b-t) = t by omega]
  have hd : j ∣ j.choose t * t := by
    cases j with
    | zero => omega
    | succ u =>
      cases t with
      | zero => simp
      | succ v => exact ⟨u.choose v, (Nat.add_one_mul_choose_eq u v).symm⟩
  refine dvd_trans (b := (a+b).choose b * (t * b.choose t)) ?_
    (Nat.mul_dvd_mul_left _ (Chebyshev.mul_choose_dvd_lcmUpto ht0.ne' ht))
  rw [mul_comm t, ← mul_assoc, hid, mul_assoc]
  exact dvd_mul_of_dvd_right hd _

/-- The common multiple also clears every initial subinterval binomial. -/
theorem initial_choose_dvd (a : ℕ) {t b : ℕ} (ht : t ≤ b) :
    (a+t).choose t ∣ cover a b := by
  refine dvd_trans (b := (a+b).choose b * b.choose (b-t)) ?_
    (Nat.mul_dvd_mul_left _ (Chebyshev.choose_dvd_lcmUpto (by omega)))
  rw [Nat.choose_mul (by omega : b-t ≤ b), show a+b-(b-t) = a+t by omega,
    show b-(b-t) = t by omega]
  exact dvd_mul_left _ _

/-- A common clearing for binomial increments in both arguments. -/
def binCover (a M : ℕ) : ℕ := cover a M * M.lcmUpto

/-- Positivity of the clearing factor for binomial increments. -/
theorem binCover_pos (a M : ℕ) : 0 < binCover a M :=
  mul_pos (cover_pos _ _) (Nat.lcmUpto_pos _)

/-- Increase the selected size by a and its complement by b. A fixed
factor covers the whole triangle a+b ≤ M. -/
theorem bin_increment (x y a b M : ℕ) (hm : a+b ≤ M) :
    (x+y+(a+b)).choose (x+a) ∣ binCover (x+y) M * (x+y).choose x := by
  have h1 : (x+y+a).choose (x+a) ∣ (x+y+a).choose a * (x+y).choose x := by
    have ht := Nat.choose_mul (n := x+y+a) (k := x+a) (s := a) (by omega)
    rw [show x+y+a-a = x+y by omega, show x+a-a = x by omega] at ht
    exact ⟨_, ht.symm⟩
  have h2 : (x+y+(a+b)).choose (x+a) ∣
      (x+y+(a+b)).choose b * (x+y+a).choose (x+a) := by
    have ht := Nat.choose_mul (n := x+y+(a+b)) (k := y+b) (s := b) (by omega)
    rw [show x+y+(a+b)-b = x+y+a by omega, show y+b-b = y by omega,
      Nat.choose_symm_of_eq_add (show x+y+(a+b) = y+b+(x+a) by omega),
      Nat.choose_symm_of_eq_add (show x+y+a = y+(x+a) by omega)] at ht
    exact ⟨_, ht.symm⟩
  refine (h2.trans (Nat.mul_dvd_mul_left _ h1)).trans ?_
  rw [← mul_assoc]
  have ht := Nat.choose_mul (n := x+y+(a+b)) (k := a+b) (s := b) (by omega)
  rw [show x+y+(a+b)-b = x+y+a by omega, show a+b-b = a by omega] at ht
  rw [← ht]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (initial_choose_dvd (x+y) hm)
    ((Chebyshev.choose_dvd_lcmUpto (by omega : b ≤ a+b)).trans (Nat.lcmUpto_dvd_lcmUpto hm))) dvd_rfl

/-- The elementary binomial entropy bound, using one term of the exponential
series to estimate the factorial. -/
theorem log_choose {n b : ℕ} (hb : 0 < b) (hbn : b ≤ n) :
    log (n.choose b) ≤ entropy n b := by
  have hn := hb.trans_le hbn
  have hb' : 0 < (b : ℝ) := by positivity
  have hp : 0 < (n.choose b : ℝ) := by exact_mod_cast Nat.choose_pos hbn
  have h : (n.choose b : ℝ) ≤ exp b * ((n : ℝ) / b)^b := by
    calc
      _ ≤ (n : ℝ)^b / b.factorial := Nat.choose_le_pow_div b n
      _ = ((b : ℝ)^b / b.factorial) * ((n : ℝ) / b)^b := by
        rw [div_pow]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_div_factorial_le_exp _ hb'.le b) (by positivity)
  refine (log_le_log hp h).trans_eq ?_
  rw [log_mul (by positivity) (by positivity), log_exp, log_pow, entropy]
  ring

/-- Uniform height of the two-argument binomial clearing factor. -/
theorem log_binCover (a : ℕ) {b : ℕ} (hb : 0 < b) :
    log (binCover a b) ≤ entropy ((a:ℝ)+b) b + 2*(log 4+4)*b := by
  have hc : 0 < (a+b).choose b := Nat.choose_pos (by omega)
  have hn := Nat.lcmUpto_pos b
  rw [binCover, cover, Nat.cast_mul, Nat.cast_mul,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    ← Chebyshev.psi_eq_log_lcmUpto]
  have he := log_choose hb (by omega : b ≤ a+b)
  rw [Nat.cast_add] at he
  linarith only [he, Chebyshev.psi_le_const_mul_self (x := b) (by positivity)]

end OddZeta.SingleRow

#lint+ docBlameThm

