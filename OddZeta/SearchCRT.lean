module

import Batteries.Tactic.Lint
public import OddZeta.SearchGrid
public import OddZeta.SearchEuclid
public import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchCRT · v0.3.1

Executable Chinese remaindering and recovery in the presence of bad residues.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

/-- Product of the selected primes, with the empty product equal to one. -/
def modulus (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

/-- Positive product of primes. -/
theorem modulus_pos {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p) : 0 < modulus S :=
  prod_pos fun p h => (hp p h).pos

/-- Divisibility of the subproduct. -/
theorem modulus_dvd {G S : Finset ℕ} (h : G ⊆ S) : modulus G ∣ modulus S :=
  prod_dvd_prod_of_subset _ _ _ h

/-- An integer divisible by every chosen prime is divisible by their product. -/
theorem modulus_dvd_int {S : Finset ℕ} {a : ℤ} (hp : ∀ p ∈ S, Nat.Prime p)
    (hd : ∀ p ∈ S, (p:ℤ) ∣ a) : (modulus S:ℤ) ∣ a := by
  rw [Int.natCast_dvd]
  exact prod_primes_dvd _ (fun p h => (hp p h).prime) fun p h => Int.natCast_dvd.mp (hd p h)

/-- The omitted-prime product is invertible at that prime. -/
theorem erase_coprime {S : Finset ℕ} {p : ℕ} (hp : ∀ q ∈ S, Nat.Prime q)
    (h : p ∈ S) : IsCoprime (modulus (S.erase p):ℤ) (p:ℤ) := by
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast,
    Nat.coprime_comm, modulus, Nat.coprime_prod_right_iff]
  intro q hq
  obtain ⟨hne, hq'⟩ := mem_erase.mp hq
  exact (Nat.coprime_primes (hp p h) (hp q hq')).mpr hne.symm

/-- Independent contributions for the Chinese remainder lift. -/
def liftTerm (S : Finset ℕ) (a : ℕ → ℤ) (p : ℕ) : ℤ :=
  solve (a p) (modulus (S.erase p)) p * modulus (S.erase p)

/-- An explicit integer lift. Euclidean recovery performs the final reduction. -/
def lift (S : Finset ℕ) (a : ℕ → ℤ) : ℤ := ∑ p ∈ S, liftTerm S a p

/-- The lift agrees with each residue, including arbitrary erroneous entries. -/
theorem lift_spec {S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p) (a : ℕ → ℤ)
    {p : ℕ} (h : p ∈ S) : (p:ℤ) ∣ lift S a - a p := by
  rw [lift, ← sum_erase_add _ _ h, add_sub_assoc]
  apply dvd_add
  · apply dvd_sum
    intro q hq
    have hd : p ∣ modulus (S.erase q) :=
      dvd_prod_of_mem (fun i => i) (mem_erase.mpr ⟨(mem_erase.mp hq).1.symm, h⟩)
    exact dvd_mul_of_dvd_right (by exact_mod_cast hd : (p:ℤ) ∣ modulus (S.erase q)) _
  · rw [← dvd_neg, neg_sub]
    exact solve_spec _ (erase_coprime hp h)

/-- Reconstruct a bounded signed integer or reject a bad rational slope. -/
def recover (M h r : ℤ) : Option ℤ :=
  let w := euclid M h r
  if w.1 ≠ 0 ∧ w.1 ∣ w.2 ∧ (w.2 / w.1)^2 ≤ h^2 then some (w.2 / w.1) else none

/-- A sufficiently large good divisor forces the decoded value. -/
theorem recover_spec {G M h b r : ℤ} (hG : G ∣ M) (hr : G ∣ r - b)
    (hb : b^2 ≤ h^2) (hh : 0 < h) (hm : h < M) (hgap : 4*M*h < G^2) :
    recover M h r = some b := by
  let w := euclid M h r
  have hw : w.1 ≠ 0 ∧ M ∣ w.1 * r - w.2 ∧ w.1^2 * h < M ∧ w.2^2 ≤ M*h :=
    euclid_spec hh hm r
  have he : w.1 * b = w.2 :=
    BlockDigits.weighted hG hr hw.2.1 hb hh hw.2.2.1.le hw.2.2.2 hgap
  have hd : w.1 ∣ w.2 := ⟨b, he.symm⟩
  have he' : w.2 / w.1 = b := by rw [← he, Int.mul_ediv_cancel_left _ hw.1]
  change (if w.1 ≠ 0 ∧ w.1 ∣ w.2 ∧ (w.2 / w.1)^2 ≤ h^2 then some (w.2 / w.1)
    else none) = some b
  rw [he', ite_eq_left ⟨hw.1, hd, hb⟩]

/-- Decode a list presented only on the full prime set. No good set is an input. -/
def decode (S : Finset ℕ) (h : ℤ) (a : ℕ → ℤ) : Option ℤ :=
  recover (modulus S) h (lift S a)

/-- Bad residues may be arbitrary and the set of bad primes need not be known. -/
theorem decode_spec {G S : Finset ℕ} (hp : ∀ p ∈ S, Nat.Prime p) (hs : G ⊆ S)
    {h b : ℤ} {a : ℕ → ℤ} (hb : b^2 ≤ h^2) (hh : 0 < h)
    (hgap : 4*(modulus S:ℤ)*h < (modulus G:ℤ)^2)
    (ha : ∀ p ∈ G, (p:ℤ) ∣ a p - b) : decode S h a = some b := by
  have hG : (modulus G:ℤ) ∣ (modulus S:ℤ) := by exact_mod_cast modulus_dvd hs
  have hM : 0 < (modulus S:ℤ) := by exact_mod_cast modulus_pos hp
  have hle : (modulus G:ℤ) ≤ modulus S := by
    exact_mod_cast Nat.le_of_dvd (modulus_pos hp) (modulus_dvd hs)
  have ht : h < (modulus S:ℤ) := by
    have hx := pow_le_pow_left₀ (by positivity : 0 ≤ (modulus G:ℤ)) hle 2
    nlinarith only [hgap, hx, mul_pos hM hh, hM]
  apply recover_spec hG _ hb hh ht hgap
  apply modulus_dvd_int (fun p h => hp p (hs h))
  intro p h
  simpa only [sub_add_sub_cancel] using dvd_add (lift_spec hp a (hs h)) (ha p h)

end OddZeta.Search

#lint+ docBlameThm
