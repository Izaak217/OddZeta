module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientChannels
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.BigOperators

/-! # OddZeta.V3.QuotientPrimes · v3.0.0

Specialization to the reciprocal prime powers of §8.423. Unique factorization
verifies all the cross-power conditions for every positive step. The resulting
admissibility equivalence below concerns the isolated interior grid only.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient

open Polynomial Finset

variable {F : Type*} [Field F] [CharZero F]

/-- Rational damping p^(−N) interpreted in the coefficient field. -/
def primePoint (F : Type*) [Field F] (N : ℕ → ℕ) (p : ℕ) : F :=
  ((p : F) ^ N p)⁻¹

variable {S : Finset ℕ} {r d N : ℕ → ℕ} {h : ℕ}

/-- Prime damping parameters are nonzero. -/
theorem prime_ne_zero (hp : ∀ p ∈ S, Nat.Prime p) (N : ℕ → ℕ) :
    ∀ i ∈ S, primePoint F N i ≠ 0 := by
  intro i hi
  exact inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (hp i hi).ne_zero))

/-- No positive power of a reciprocal positive prime power is one. -/
theorem prime_pow_ne_one {p k : ℕ} (hp : Nat.Prime p) (hn : 0 < N p) (hk : 0 < k) :
    primePoint F N p ^ k ≠ 1 := by
  rw [primePoint, inv_pow, ← pow_mul, ne_eq, inv_eq_one]
  intro he
  have he' : p ^ (N p * k) = 1 := by exact_mod_cast he
  have hd : p ∣ p ^ (N p * k) := dvd_pow_self p (Nat.mul_pos hn hk).ne'
  rw [he'] at hd
  exact hp.ne_one (Nat.eq_one_of_dvd_one hd)

/-- The finite set of prime orbits is disjoint from the circle factor. -/
theorem prime_circle (hp : ∀ p ∈ S, Nat.Prime p) (hn : ∀ p ∈ S, 0 < N p) (r : ℕ → ℕ) :
    ∀ i ∈ S, primePoint F N i ^ 2 ≠ (-1 : F) ^ r i := by
  intro i hi he
  apply prime_pow_ne_one (F := F) (hp i hi) (hn i hi) (by decide : 0 < 2 * 2)
  rw [pow_mul, he, ← pow_mul, Nat.mul_comm (r i), pow_mul, neg_one_sq, one_pow]

/-- Unequal primes remain separated after every positive step, without any
coprimality hypothesis on the orbit lengths. -/
theorem prime_separated (hp : ∀ p ∈ S, Nat.Prime p) (hn : ∀ p ∈ S, 0 < N p)
    (hr : ∀ p ∈ S, 0 < r p) (hh : 0 < h) : Separated S r (primePoint F N) h := by
  intro i hi j hj hne he
  simp only [primePoint, inv_pow, inv_inj, ← pow_mul] at he
  have he' : j ^ (N j * (h * r i)) = i ^ (N i * (h * r j)) := by
    simp only [Nat.mul_assoc] at he
    exact_mod_cast he
  apply hne
  apply Nat.prime_eq_prime_of_dvd_pow (m := N j * (h * r i)) (hp i hi) (hp j hj)
  rw [he']
  exact dvd_pow_self i (Nat.mul_pos (hn i hi) (Nat.mul_pos hh (hr j hj))).ne'

/-- The exact step condition from the note separates oddness and orbit arithmetic. -/
theorem admissible_step (S : Finset ℕ) (r : ℕ → ℕ) (h : ℕ) :
    h.Coprime (2 * ∏ i ∈ S, r i) ↔ Odd h ∧ ∀ i ∈ S, h.Coprime (r i) := by
  rw [Nat.coprime_mul_iff_right, Nat.coprime_two_right, Nat.coprime_prod_right_iff]

/-- The prime grid needs no extra assumptions on separation to apply the filtered
finite coefficient identity, for any prescribed K and B. -/
theorem prime_filtered (hp : ∀ p ∈ S, Nat.Prime p) (hn : ∀ p ∈ S, 0 < N p)
    (hr : ∀ p ∈ S, 0 < r p) (hd : 0 < ∑ p ∈ S, r p * d p) (K B : F[X]) (s : ℕ) :
    let c := primePoint F N
    ∃ U T : F[X], B = grid S r d c * U + circle F s * T ∧
      ∀ b h M : ℕ, b + (∑ i ∈ S, r i * d i) * h ≤ M →
        window (gridWeights S r d c h) (corrected (circle F s * grid S r d c) K B s M) b h =
          (∏ i ∈ S, (1 - c i ^ h) ^ d i) * (K.eval 1 * harmonic F s M) +
            window (gridWeights S r d c h) (residual (circle F s) (U * input F s M)) b h :=
  finite_grid hr (prime_ne_zero hp N) hd (prime_circle hp hn r) K B s

/-- The harmonic channel is scaled by a nonzero factor for every positive step. -/
theorem prime_scale_ne_zero (hp : ∀ p ∈ S, Nat.Prime p) (hn : ∀ p ∈ S, 0 < N p)
    (hh : 0 < h) (d : ℕ → ℕ) :
    (∏ i ∈ S, (1 - primePoint F N i ^ h) ^ d i) ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i hi
  exact pow_ne_zero _ (sub_ne_zero.mpr (prime_pow_ne_one (hp i hi) (hn i hi) hh).symm)

/-- Exact admissibility for the isolated prime grid. The first d entries suffice
in the positive direction. For a forbidden step even the entire sequence fails. -/
theorem prime_detection_iff (F : Type*) [Field F] [CharZero F] (hne : S.Nonempty)
    (hp : ∀ p ∈ S, Nat.Prime p) (hn : ∀ p ∈ S, 0 < N p) (hr : ∀ p ∈ S, 0 < r p)
    (hd : ∀ p ∈ S, 0 < d p) (hh : 0 < h) (b : ℕ) :
    let H := grid S r d (primePoint F N)
    (∀ P : F[X], (∀ j : ℕ, residual H P (b + j * h) = 0) → H ∣ P) ↔
      h.Coprime (∏ i ∈ S, r i) := by
  intro H
  have hc := prime_ne_zero (F := F) hp N
  have hs := prime_separated (F := F) hp hn hr hh
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro hrec i hi
    by_contra hbad
    obtain ⟨P, hP, hv⟩ := grid_collision hr hc hd hh hs hi hbad b
    exact hP (hrec P hv)
  · intro hcop P hv
    have hpos : 0 < ∑ i ∈ S, r i * d i :=
      sum_pos (fun i hi => Nat.mul_pos (hr i hi) (hd i hi)) hne
    exact (grid_detects hr hc hpos hh hs hcop b P).mp fun j _ => hv j

end OddZeta.V3.Quotient

#lint+ docBlameThm
