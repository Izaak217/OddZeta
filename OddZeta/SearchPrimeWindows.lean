module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SearchPrimeBands
/-! # OddZeta.SearchPrimeWindows · v0.3.1 -/

@[expose] public section

namespace OddZeta.Search
open Finset Real

open Kernel Kernel.Den SingleRow Chebyshev

variable {n N p : ℕ}

/-- The retained complement of T is exactly on the no-carry side. -/
theorem persistent_mod (hn : 0<n) (hl : n≤N) (hr : Room n N) (h : p ∈ persistent n N) :
    n%p + N%p < p ∧ p ≤ N+n := by
  obtain ⟨hp,ho⟩ := mem_sdiff.mp h
  obtain ⟨hu,hpr⟩ := Nat.mem_primesLE.mp hp
  let _ : Fact p.Prime := ⟨hpr⟩
  rw [mem_union,not_or] at ho
  have hs := (strip_data hn hl hr hpr ho.1).2.1
  refine ⟨?_,hu⟩
  by_contra! hc
  apply ho.2
  have h0 : T n N ≠ 0 := Nat.choose_ne_zero (by omega)
  refine Nat.mem_primeFactors.mpr ⟨hpr,?_,h0⟩
  rw [dvd_iff_multiplicity_ne_zero h0,T,binom_value hs,ite_eq_left hc]
  exact one_ne_zero

/-- Above n, a persistent prime in the central carry band must lie
in the interval M/2<p≤N. -/
theorem first_window (hn : 0<n) (hl : n≤N) (hu : N≤2*n) (hr : Room n N)
    (h : p ∈ persistent n N) (hp : p ∈ firstBand n) : p ∈ firstWindow n N := by
  obtain ⟨ha,_,hpr⟩ := first_mem.mp hp
  obtain ⟨hc,hb⟩ := persistent_mod hn hl hr h
  rw [Nat.mod_eq_of_lt ha] at hc
  have hpN : p≤N := by
    by_contra! h
    rw [Nat.mod_eq_of_lt h] at hc
    omega
  have he : N/p=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hd := Nat.div_add_mod N p
  rw [he,mul_one] at hd
  rw [firstWindow,primeBand_mem (by positivity) (by positivity),div_lt_iff₀ (by norm_num)]
  exact ⟨by exact_mod_cast (show N+n<p*2 by omega),Nat.cast_le.mpr hpN,hpr⟩

/-- On the second central band a persistent prime must be in M/4<p≤N/2.
The quotient of N by p cannot be one. -/
theorem second_window (hn : 0<n) (hl : n≤N) (hu : 2*N≤3*n) (hr : Room n N)
    (h : p ∈ persistent n N) (hp : p ∈ secondBand n) : p ∈ secondWindow n N := by
  obtain ⟨ha,hb,hpr⟩ := second_mem.mp hp
  have hc := (persistent_mod hn hl hr h).1
  have he : n/p=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have hd := Nat.div_add_mod n p
  rw [he,mul_one] at hd
  have hd' := Nat.div_add_mod N p
  have hpN : 2*p≤N := by
    by_contra! h
    have he' : N/p=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [he',mul_one] at hd'
    omega
  have he' : N/p=2 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [he'] at hd'
  rw [secondWindow,primeBand_mem (by positivity) (by positivity),
    div_lt_iff₀ (by norm_num),le_div_iff₀ (by norm_num)]
  exact ⟨by exact_mod_cast (show N+n<p*4 by omega),by exact_mod_cast (show p*2≤N by omega),hpr⟩

/-- Removing a central band from the total prime support and restoring
only its allowed window bounds the central loss. -/
theorem loss_window {S A : Finset ℕ} (hs : S ⊆ n.centralBinom.primeFactors)
    (ha : ∀ p ∈ persistent n N, p ∈ S → p ∈ A) :
    mass (centralLoss n N) ≤ 2*(n:ℝ)*log 2 - mass S + mass A := by
  have hsub : centralLoss n N ⊆ (n.centralBinom.primeFactors \ S) ∪ A := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hp
    by_cases h : p ∈ S
    · exact mem_union_right _ (ha p h₁ h)
    exact mem_union_left _ (mem_sdiff.mpr ⟨h₂,h⟩)
  have htot := (mass_divisors (S:=n.centralBinom.primeFactors) (Nat.centralBinom_pos n)
    (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (fun _ hp => (Nat.mem_primeFactors.mp hp).2.1)).trans (log_central_le n)
  have he : mass (n.centralBinom.primeFactors \ S) + mass S = mass n.centralBinom.primeFactors :=
    sum_sdiff hs
  linarith only [mass_union_le hsub,htot,he]

/-- Two-band central loss with exact masses. -/
theorem loss_near (hn : 8≤n) (hl : n≤N) (hu : 2*N ≤ 3*n) (hr : Room n N) :
    mass (centralLoss n N) ≤ 2*(n:ℝ)*log 2 - (mass (firstBand n) + mass (secondBand n)) +
      (mass (firstWindow n N) + mass (secondWindow n N)) := by
  have h := loss_window (N:=N) (A:=firstWindow n N ∪ secondWindow n N) (bands_subset hn)
    (fun _ hp hb => (mem_union.mp hb).elim
      (fun h => mem_union_left _ (first_window (by omega) hl (by omega) hr hp h))
      (fun h => mem_union_right _ (second_window (by omega) hl hu hr hp h)))
  have he : mass (firstBand n ∪ secondBand n) = mass (firstBand n) + mass (secondBand n) :=
    sum_union (bands_disjoint n)
  rw [he] at h
  exact h.trans (add_le_add_right (mass_union_le (Subset.refl _)) _)

/-- One-band central loss with exact masses. -/
theorem loss_mid (hn : 8≤n) (hl : n≤N) (hu : N ≤ 2*n) (hr : Room n N) :
    mass (centralLoss n N) ≤ 2*(n:ℝ)*log 2 - mass (firstBand n) + mass (firstWindow n N) :=
  loss_window (subset_union_left.trans (bands_subset hn))
    (fun _ hp hb => first_window (by omega) hl hu hr hp hb)

end OddZeta.Search

#lint+ docBlameThm

