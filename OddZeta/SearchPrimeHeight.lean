module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SearchPrimeHorizontal
public import OddZeta.SearchPrimeEntropy
/-! # OddZeta.SearchPrimeHeight · v0.3.1 -/

@[expose] public section

namespace OddZeta.Search
open Finset Real

open Kernel Kernel.Den SingleRow Filter

/-- Persistent primes that also carry in the central binomial. -/
noncomputable def centralLoss (n N : ℕ) : Finset ℕ :=
  persistent n N ∩ n.centralBinom.primeFactors

/-- The part shared with Q can remove at most the five grid orders
at a central carry. -/
theorem H_order {n N p : ℕ} (hn : 0<n) (hl : n≤N) (hr : Room n N)
    (h : p ∈ persistent n N) :
    (7:ℝ)-5*inc (centralLoss n N) p ≤ (H n N).factorization p := by
  obtain ⟨hq,hQ⟩ := persistent_orders hn hl hr h
  have hpr := Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1
  let _ : Fact p.Prime := ⟨hpr⟩
  have hd := (mem_sdiff.mp h).2
  rw [mem_union,not_or] at hd
  have hs := (strip_data hn hl hr hpr hd.1).2.1
  have hc := central_cap (by omega : 2*n<p*p)
  have hS := (Nat.pos_of_dvd_of_pos (shared_dvd (Q n) (H n N)) (Q_pos hn)).ne'
  have h' := ((Nat.factorization_le_iff_dvd hS (Q_pos hn).ne').mpr
    (shared_dvd (Q n) (H n N))) p
  rw [qmin,Nat.factorization_mul (H_pos n N).ne' hS,Finsupp.add_apply] at hq
  simp only [inc,centralLoss,mem_inter,and_iff_right h]
  split
  next hc' =>
    have h₂ : 2 ≤ (H n N).factorization p := by omega
    norm_num
    exact_mod_cast h₂
  next hc' =>
    have hz : ¬p ∣ n.centralBinom := fun hd' =>
      hc' (Nat.mem_primeFactors.mpr ⟨hpr,hd',Nat.centralBinom_ne_zero n⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hz] at hQ
    have h₇ : 7 ≤ (H n N).factorization p := by omega
    norm_num
    exact_mod_cast h₇

/-- A lower bound for log H retaining the full overlap loss. -/
theorem H_lower {n N : ℕ} (hn : 0<n) (hl : n≤N) (hr : Room n N) :
    7*mass (persistent n N) - 5*mass (centralLoss n N) ≤ log (H n N) := by
  have ht := order_weight (H_pos n N) (persistent n N)
  have h : centralLoss n N ⊆ persistent n N := inter_subset_left
  rw [mass_eq h,mass,mul_sum,mul_sum,← sum_sub_distrib]
  refine (sum_le_sum ?_).trans ((le_add_of_nonneg_right (mass_nonneg _)).trans ht)
  intro p hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (H_order hn hl hr hp)
    (log_natCast_nonneg p))
  exact le_of_eq (by ring)

/-- The lower bound for H/√U follows from the grid identity, without
estimating the contribution of the other orders of U separately. -/
theorem HU_finite {n N : ℕ} (hn : 0<n) (hl : n≤N) (hr : Room n N) :
    7*mass (persistent n N) - (5/2)*mass (centralLoss n N) - log (Q n)/2 ≤
      log ((H n N:ℝ) / √(U n N:ℝ)) := by
  have hu := U_pos hn N
  have hq := qmin_pos hn N
  have hQ := Q_pos hn
  have hH := H_pos n N
  have ht := congrArg (fun x : ℕ => log (x:ℝ)) (qmin_mul n N)
  rw [Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at ht
  rw [log_div (by positivity) (by positivity),log_sqrt (by positivity)]
  linarith only [ht,H_lower hn hl hr,joint_weight hn hl hr,log_natCast_nonneg (K0 n N)]

/-- The central loss is always a subset of the prime support of B. -/
theorem central_loss {n N : ℕ} :
    mass (centralLoss n N) ≤ 2*(n:ℝ)*log 2 := by
  refine (mass_divisors (Nat.centralBinom_pos n) ?_ ?_).trans (log_central_le n)
  · exact fun _ hp => Nat.prime_of_mem_primeFactors (mem_inter.mp hp).2
  · exact fun _ hp => (Nat.mem_primeFactors.mp (mem_inter.mp hp).2).2.1

end OddZeta.Search

#lint+ docBlameThm

