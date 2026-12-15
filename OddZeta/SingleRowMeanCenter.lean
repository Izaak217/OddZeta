module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowPair
public import OddZeta.SingleRowMeanCount
/-! # OddZeta.SingleRowMeanCenter · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Chebyshev

/-- The integer denominator center for the arbitrary upper index M. -/
def numCenter (s M n : ℕ) : ℕ :=
  (∏ p ∈ M.primesLE, p)^s * M.choose n *
    ∏ p ∈ (Nat.gcd (M.choose n) n.centralBinom).primeFactors, p

/-- Positive integer representative of the center. -/
theorem numCenter_pos {M n : ℕ} (hm : n ≤ M) (s : ℕ) : 0 < numCenter s M n :=
  mul_pos (mul_pos (pow_pos (prime_product_pos
    (fun _ hp => Nat.prime_of_mem_primesLE hp)) _) (Nat.choose_pos hm))
    (prime_product_pos (fun _ hp => Nat.prime_of_mem_primeFactors hp))

/-- The common primes, with the explicit upper cutoff in the paper. -/
theorem common_primes {M n : ℕ} (hm : n ≤ M) :
    (Nat.gcd (M.choose n) n.centralBinom).primeFactors =
      M.primesLE.filter (fun p => p ∣ M.choose n ∧ p ∣ n.centralBinom) := by
  have hd : Nat.gcd (M.choose n) n.centralBinom ∣ M.lcmUpto :=
    (Nat.gcd_dvd_left _ _).trans (choose_dvd_lcmUpto hm)
  have h := Nat.primeFactors_mono hd (Nat.lcmUpto_ne_zero M)
  rw [Nat.primeFactors_lcmUpto] at h
  ext p
  rw [mem_filter]
  constructor
  · intro hp
    exact ⟨h hp,Nat.dvd_gcd_iff.mp (Nat.mem_primeFactors.mp hp).2.1⟩
  · rintro ⟨hp,h1,h2⟩
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE hp,Nat.dvd_gcd h1 h2,
      (Nat.gcd_pos_of_pos_right _ (Nat.centralBinom_pos _)).ne'⟩

/-- Logarithmic expansion of the arbitrary integer center. -/
theorem numCenter_log {M n : ℕ} (hm : n ≤ M) (s : ℕ) :
    log (numCenter s M n) = s*theta M + log (M.choose n) +
      log (∏ p ∈ (Nat.gcd (M.choose n) n.centralBinom).primeFactors, p : ℕ) := by
  have hp : 0 < primorial M := primorial_pos M
  have hb := Nat.choose_pos hm
  have hr : 0 < ∏ p ∈ (Nat.gcd (M.choose n) n.centralBinom).primeFactors, p :=
    prime_product_pos (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  rw [numCenter,← primorial_eq_prod_primesLE,theta_eq_log_primorial,Nat.floor_natCast,
    Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow]

/-- The literal B_s(n,N) in the two-parameter estimate. -/
noncomputable def movingCenter (s n N : ℕ) : ℝ :=
  s*theta (N+n:ℕ) + log ((N+n).choose n) +
    mass ((N+n).primesLE.filter fun p => p ∣ (N+n).choose n ∧ p ∣ n.centralBinom)

/-- The two-parameter center includes every common prime exactly once. -/
theorem movingCenter_log (s n N : ℕ) :
    movingCenter s n N = log (numCenter s (N+n) n) := by
  rw [numCenter_log (by omega : n ≤ N+n),log_radical,common_primes (by omega : n ≤ N+n)]
  rfl

/-- The explicit prime-fluctuation center on the double grid. -/
noncomputable def diagCenter (s n : ℕ) : ℝ := s*theta (2*n:ℕ) + 4*n*log 2

/-- Exact comparison with the integer center on the double grid. -/
theorem diag_center_diff {n : ℕ} (hn : 0<n) (s : ℕ) :
    |log (center s 2 n) - diagCenter s n| ≤
      2*log (2*n+1:ℕ)+(psi (2*n:ℕ) - theta (2*n:ℕ)) := by
  change |log (numCenter s (2*n) n) - diagCenter s n| ≤ _
  have hm := Nat.centralBinom_pos n
  have hb := Witness.bin_finite (B:=2) le_rfl hn
  have hr := Witness.radical_bounds hm
    (m:=2*n) (by rw [Nat.centralBinom_eq_two_mul_choose]; exact choose_dvd_lcmUpto (by omega))
  have he : Witness.binRate 2 = 2*log 2 := by norm_num [Witness.binRate]
  rw [he,← Nat.centralBinom_eq_two_mul_choose] at hb
  rw [numCenter_log (by omega : n ≤ 2*n),← Nat.centralBinom_eq_two_mul_choose,
    Nat.gcd_self,diagCenter,psi_eq_log_lcmUpto,theta_eq_log_primorial,Nat.floor_natCast]
  apply abs_le.mpr
  constructor <;> linarith only [hr.1,hr.2,hb.1,hb.2,log_natCast_nonneg (2*n+1)]

end OddZeta.SingleRow

#lint+ docBlameThm

