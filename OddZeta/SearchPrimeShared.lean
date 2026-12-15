module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SearchPrimeOverlap
/-! # OddZeta.SearchPrimeShared · v0.3.1 -/

@[expose] public section

namespace OddZeta.Search
open Finset Real

open Kernel Kernel.Den SingleRow Filter

/-- At a central carry among the retained no-carry primes, all five
orders of the grid are shared. The exact remaining order of H is two. -/
theorem overlap_orders {n N p : ℕ} (hn : 0<n) (hl : n≤N) (hr : Room n N)
    (h : p ∈ centralLoss n N) :
    (H n N).factorization p = 2 ∧ (U n N).factorization p = 0 ∧
      (shared (Q n) (H n N)).factorization p = 5 := by
  have hp := (mem_inter.mp h).1
  obtain ⟨hq,hQ⟩ := persistent_orders hn hl hr hp
  have h₀ := H_order hn hl hr hp
  rw [inc,ite_eq_left h] at h₀
  have h₂ : 2 ≤ (H n N).factorization p := by
    exact_mod_cast (show (2:ℝ) ≤ (H n N).factorization p by linarith only [h₀])
  rw [overlap_retained hn hl hr] at h
  obtain ⟨hpr,hs,_,hc,_⟩ := mem_filter.mp (Finset.mem_sdiff.mp h).1
  have hP := Nat.prime_of_mem_primesLE hpr
  let _ : Fact p.Prime := ⟨hP⟩
  rw [Nat.factorization_def n.centralBinom hP,central_value (by omega),ite_eq_left hc] at hQ
  have hd : p ∣ H n N := by
    simpa only [pow_one] using
      (hP.pow_dvd_iff_le_factorization (H_pos n N).ne').mpr (show 1≤(H n N).factorization p by omega)
  have hu : ¬p ∣ U n N := fun h' =>
    (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hP,h',hd⟩) (U_coprime hn N)
  have hS := (Nat.pos_of_dvd_of_pos (shared_dvd (Q n) (H n N)) (Q_pos hn)).ne'
  have hU := Nat.factorization_eq_zero_of_not_dvd hu
  have hmul := congrArg (fun z : ℕ => z.factorization p) (U_mul n N)
  rw [Nat.factorization_mul hS (U_pos hn N).ne',Finsupp.add_apply,hU,hQ] at hmul
  rw [qmin,Nat.factorization_mul (H_pos n N).ne' hS,Finsupp.add_apply] at hq
  exact ⟨by omega,hU,by omega⟩

/-- Every persistent prime outside the central carry set contributes
exactly seven orders to the reduced scaled denominator. -/
theorem noncentral_orders {n N p : ℕ} (hn : 0<n) (hl : n≤N) (hr : Room n N)
    (h : p ∈ persistent n N) (hc : p ∉ centralLoss n N) :
    (H n N).factorization p = 7 := by
  have h₀ := H_order hn hl hr h
  rw [inc,ite_eq_right hc] at h₀
  have h₇ : 7 ≤ (H n N).factorization p := by
    exact_mod_cast (show (7:ℝ) ≤ (H n N).factorization p by linarith only [h₀])
  have hq := (persistent_orders hn hl hr h).1
  have hS := (Nat.pos_of_dvd_of_pos (shared_dvd (Q n) (H n N)) (Q_pos hn)).ne'
  rw [qmin,Nat.factorization_mul (H_pos n N).ne' hS,Finsupp.add_apply] at hq
  omega

/-- Finite upper bound on the residual modulus at the retained support. -/
theorem U_upper {n N : ℕ} (hn : 0<n) (hl : n≤N) (hr : Room n N) :
    log (U n N) ≤ log (Q n) - 5*mass (centralLoss n N) := by
  have hs := Nat.pos_of_dvd_of_pos (shared_dvd (Q n) (H n N)) (Q_pos hn)
  have ht := order_weight hs (centralLoss n N)
  have hh : 5*mass (centralLoss n N) ≤ log (shared (Q n) (H n N)) := by
    rw [mass,mul_sum]
    refine (sum_le_sum ?_).trans ((le_add_of_nonneg_right (mass_nonneg _)).trans ht)
    intro p hp
    rw [(overlap_orders hn hl hr hp).2.2,Nat.cast_ofNat]
  have hu := congrArg (fun z : ℕ => log z) (U_mul n N)
  rw [Nat.cast_mul,log_mul (by positivity) (Nat.cast_ne_zero.mpr (U_pos hn N).ne')] at hu
  linarith only [hh,hu]

end OddZeta.Search

#lint+ docBlameThm

