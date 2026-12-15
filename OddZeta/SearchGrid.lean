module

import Batteries.Tactic.Lint
public import OddZeta.SearchData
public import OddZeta.Recovery
public import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchGrid · v0.3.1

The exact minimum denominator on the original grid and its attaining correction.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

/-- The shared factor divides the original grid. -/
theorem shared_dvd (D h : ℕ) : shared D h ∣ D := Nat.gcd_dvd_left _ _

/-- The shared factor is supported on primes dividing the second input. -/
theorem shared_dvd_pow (D h : ℕ) : shared D h ∣ h^(Nat.log 2 D + 1) :=
  Nat.gcd_dvd_right _ _

/-- Exact decomposition of the positive denominator into its two parts. -/
theorem shared_mul (D h : ℕ) : shared D h * (D / shared D h) = D :=
  Nat.mul_div_cancel' (shared_dvd D h)

/-- Removing the shared factor removes each common prime with full multiplicity. -/
theorem quotient_coprime {D : ℕ} (hD : 0 < D) (h : ℕ) :
    (D / shared D h).Coprime h := by
  apply Nat.coprime_of_dvd
  intro p hp hpu hph
  have hd : shared D h * p ∣ D := by
    convert Nat.mul_dvd_mul_left (shared D h) hpu using 1
    rw [shared_mul]
  have hh : ∀ j ≤ Nat.log 2 D + 1, p^j ∣ shared D h := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      apply Nat.dvd_gcd
      · rw [pow_succ]
        exact (Nat.mul_dvd_mul_right (ih (by omega)) p).trans hd
      · exact (pow_dvd_pow_of_dvd hph _).trans (pow_dvd_pow h hj)
  have ht := Nat.le_of_dvd hD ((hh _ le_rfl).trans (shared_dvd D h))
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) D).not_ge
    ((Nat.pow_le_pow_left hp.two_le _).trans ht)

/-- Every divisor prime to the second input divides the quotient. -/
theorem largest_quotient {D h d : ℕ} (hd : d ∣ D) (hc : d.Coprime h) :
    d ∣ D / shared D h := by
  have ht := (hc.pow_right _).coprime_dvd_right (shared_dvd_pow D h)
  apply ht.dvd_of_dvd_mul_left
  rw [shared_mul]
  exact hd

/-- Exact product decomposition of the original denominator. -/
theorem U_mul (n N : ℕ) : shared (Q n) (H n N) * U n N = Q n := shared_mul _ _

/-- The prime-to-denominator part is positive. -/
theorem U_pos {n : ℕ} (hn : 0 < n) (N : ℕ) : 0 < U n N := by
  have h : 0 < shared (Q n) (H n N) * U n N := by rw [U_mul]; exact Q_pos hn
  exact Nat.pos_of_mul_pos_left h

/-- Coprimality of the residual modulus and scaled denominator. -/
theorem U_coprime {n : ℕ} (hn : 0 < n) (N : ℕ) : (U n N).Coprime (H n N) :=
  quotient_coprime (Q_pos hn) _

/-- Exact identity behind the minimum-denominator expression. -/
theorem qmin_mul (n N : ℕ) : qmin n N * U n N = H n N * Q n := by
  rw [qmin, mul_assoc, U_mul]

/-- Integer solution of x times B congruent to A modulo M. -/
def solve (A B M : ℤ) : ℤ := (A * Int.gcdA B M) % M

/-- The Bezout formula is a valid solution for every invertible multiplier. -/
theorem solve_spec (A : ℤ) {B M : ℤ} (h : IsCoprime B M) :
    M ∣ A - solve A B M * B := by
  have he := Int.gcd_eq_gcd_ab B M
  rw [Int.isCoprime_iff_gcd_eq_one.mp h, Nat.cast_one] at he
  refine ⟨A * Int.gcdB B M + B * ((A * Int.gcdA B M) / M), ?_⟩
  unfold solve
  linear_combination A * he - B * (Int.emod_add_mul_ediv (A * Int.gcdA B M) M)

/-- The residue allowing the largest possible cancellation. -/
noncomputable def beta (n N : ℕ) : ℤ := solve (A n N) (H n N) (U n N)

/-- The canonical residue identifies an attaining correction without any search. -/
theorem beta_spec {n : ℕ} (hn : 0 < n) (N : ℕ) :
    (U n N:ℤ) ∣ A n N - beta n N * H n N := by
  apply solve_spec
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
  exact (U_coprime hn N).symm

/-- The gcd governing the exact cancellation on the grid. -/
noncomputable def cancelPart (n N : ℕ) (a : ℤ) : ℕ :=
  (U n N).gcd (A n N + a * H n N).natAbs

/-- Exact reduced denominator at any start and correction. -/
theorem q_eq {n : ℕ} (hn : 0 < n) (N : ℕ) (a : ℤ) :
    q n N a = H n N * Q n / cancelPart n N a := by
  have hp := H_pos n N
  have hq := Q_pos hn
  have he : R7 n N + (a:ℚ) / Q n =
      mkRat (A n N + a * H n N) (H n N * Q n) := by
    rw [Rat.mkRat_eq_div]
    push_cast
    have hh : (H n N:ℚ) ≠ 0 := by positivity
    have hq' : (Q n:ℚ) ≠ 0 := by positivity
    have ht := (eq_div_iff hh).mp (scaled n N)
    field_simp
    linear_combination ht
  have hc : (H n N).Coprime (A n N + a * H n N).natAbs := by
    simpa only [Int.natAbs_natCast] using
      Int.isCoprime_iff_nat_coprime.mp (Recovery.translate (reduced n N) a).symm
  have hs := (hc.pow_left _).coprime_dvd_left (shared_dvd_pow (Q n) (H n N))
  rw [q, he, Rat.den_mkRat, ite_eq_right (Nat.mul_pos hp hq).ne',
    hc.gcd_mul_left_cancel]
  congr 1
  exact (congrArg (fun t => t.gcd (A n N + a * H n N).natAbs) (U_mul n N).symm).trans
    (hs.gcd_mul_left_cancel (U n N))

/-- The exact positive multiplier above the minimum denominator. -/
noncomputable def multiplier (n N : ℕ) (a : ℤ) : ℕ := U n N / cancelPart n N a

/-- The cancellation factor times the multiplier equals the residual modulus. -/
theorem cancel_mul (n N : ℕ) (a : ℤ) :
    cancelPart n N a * multiplier n N a = U n N :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

/-- Every actual denominator is an integral multiple of the minimum. -/
theorem q_multiple {n : ℕ} (hn : 0 < n) (N : ℕ) (a : ℤ) :
    q n N a = qmin n N * multiplier n N a := by
  rw [q_eq hn, ← qmin_mul, multiplier, cancelPart, Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _)]

/-- The multiplier is positive at every positive order. -/
theorem multiplier_pos {n : ℕ} (hn : 0 < n) (N : ℕ) (a : ℤ) :
    0 < multiplier n N a := by
  have h : 0 < cancelPart n N a * multiplier n N a := by rw [cancel_mul]; exact U_pos hn N
  exact Nat.pos_of_mul_pos_left h

/-- Lower bound for every correction. -/
theorem qmin_le {n : ℕ} (hn : 0 < n) (N : ℕ) (a : ℤ) : qmin n N ≤ q n N a := by
  rw [q_multiple hn]
  exact Nat.le_mul_of_pos_right _ (multiplier_pos hn N a)

/-- The minimum denominator is attained at the explicit negative residue. -/
theorem q_beta {n : ℕ} (hn : 0 < n) (N : ℕ) :
    q n N (-beta n N) = qmin n N := by
  have hd : cancelPart n N (-beta n N) = U n N := by
    rw [cancelPart, neg_mul, ← sub_eq_add_neg]
    exact Nat.gcd_eq_left (Int.natCast_dvd.mp (beta_spec hn N))
  rw [q_multiple hn, multiplier, hd, Nat.div_self (U_pos hn N), mul_one]

/-- Solution of the minimum-denominator problem on the original grid. -/
theorem qmin_attained {n : ℕ} (hn : 0 < n) (N : ℕ) :
    ∃ a, q n N a = qmin n N := ⟨_, q_beta hn N⟩

end OddZeta.Search

#lint+ docBlameThm
