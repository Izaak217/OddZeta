module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SearchPrimeHeight
/-! # OddZeta.SearchPrimeBands · v0.3.1 -/

@[expose] public section

namespace OddZeta.Search
open Finset Real

open Kernel Kernel.Den SingleRow Chebyshev Filter

/-- Primes in the half-open real interval (x,y]. -/
noncomputable def primeBand (x y : ℝ) : Finset ℕ := ⌊y⌋₊.primesLE \ ⌊x⌋₊.primesLE

/-- A prime in a real interval retains both endpoint inequalities exactly. -/
theorem primeBand_mem {x y : ℝ} {p : ℕ} (hx : 0≤x) (hy : 0≤y) :
    p ∈ primeBand x y ↔ x<p ∧ (p:ℝ)≤y ∧ p.Prime := by
  rw [primeBand,Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE,
    Nat.le_floor_iff hy,Nat.le_floor_iff hx]
  constructor
  · exact fun h => ⟨lt_of_not_ge (fun ht => h.2 ⟨ht,h.1.2⟩),h.1⟩
  · exact fun h => ⟨h.2,fun ht => h.1.not_ge ht.1⟩

/-- Exact interval weight, including both endpoints as in theta. -/
theorem primeBand_mass {x y : ℝ} (h : x≤y) :
    mass (primeBand x y) = theta y-theta x := by
  have hs : ⌊x⌋₊.primesLE ⊆ ⌊y⌋₊.primesLE := by
    intro p hp
    obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hl.trans (Nat.floor_mono h),hp⟩
  have ht (a : ℝ) : theta a = ∑ p ∈ ⌊a⌋₊.primesLE, log p := by
    rw [← theta_eq_sum_primesLE_log,theta_eq_log_primorial,
      theta_eq_log_primorial,Nat.floor_natCast]
  rw [primeBand,mass,ht x,ht y]
  exact eq_sub_of_add_eq (sum_sdiff hs)

/-- First full central carry band. -/
noncomputable def firstBand (n : ℕ) := primeBand n (2*n)

/-- Second full central carry band. -/
noncomputable def secondBand (n : ℕ) := primeBand (n/2) (2*n/3)

/-- Allowed part of the first band for a persistent prime. -/
noncomputable def firstWindow (n N : ℕ) := primeBand (((N:ℝ)+n)/2) N

/-- Allowed part of the second band for a persistent prime. -/
noncomputable def secondWindow (n N : ℕ) := primeBand (((N:ℝ)+n)/4) (N/2)

variable {n N p : ℕ}

/-- Natural-number form of the upper central band. -/
theorem first_mem : p ∈ firstBand n ↔ n<p ∧ p ≤ 2*n ∧ p.Prime := by
  rw [firstBand,primeBand_mem (by positivity) (by positivity)]
  norm_cast

/-- Natural-number form of the lower central band. -/
theorem second_mem : p ∈ secondBand n ↔ n<2*p ∧ 3*p ≤ 2*n ∧ p.Prime := by
  rw [secondBand,primeBand_mem (by positivity) (by positivity),
    div_lt_iff₀ (by norm_num : (0:ℝ)<2),le_div_iff₀ (by norm_num : (0:ℝ)<3),
    mul_comm (p:ℝ) 2,mul_comm (p:ℝ) 3]
  norm_cast

/-- Both complete bands contribute to the central binomial support. -/
theorem bands_subset (hn : 8≤n) : firstBand n ∪ secondBand n ⊆ n.centralBinom.primeFactors := by
  intro p hp
  rw [mem_union,first_mem,second_mem] at hp
  have hpr : p.Prime := hp.elim (fun h => h.2.2) (fun h => h.2.2)
  let _ : Fact p.Prime := ⟨hpr⟩
  have hs : 2*n<p*p := (show 2*n<4*p by omega).trans_le
    (Nat.mul_le_mul_right p (by omega))
  have hmod : p ≤ 2*(n%p) := by
    rcases hp with h | h
    · rw [Nat.mod_eq_of_lt h.1]; exact h.2.1
    · have he : n/p=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have hd := Nat.div_add_mod n p
      rw [he,mul_one] at hd
      omega
  refine Nat.mem_primeFactors.mpr ⟨hpr,?_,Nat.centralBinom_ne_zero n⟩
  rw [hpr.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n),carry_index hs,ite_eq_left hmod]

/-- The two central bands are disjoint, with closed upper and open lower bounds. -/
theorem bands_disjoint (n : ℕ) : Disjoint (firstBand n) (secondBand n) := by
  apply disjoint_left.mpr
  intro p hp h
  have hf := first_mem.mp hp
  have hs := second_mem.mp h
  omega

end OddZeta.Search

#lint+ docBlameThm

