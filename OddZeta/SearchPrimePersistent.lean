module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SearchPrimeBase
/-! # OddZeta.SearchPrimePersistent · v0.3.1 -/

@[expose] public section

namespace OddZeta.Search
open Finset Real

open Kernel Kernel.Den SingleRow Chebyshev Filter

/-- An explicit numerical condition ensuring that the cube-root cutoff
keeps every retained prime in the one-digit regime. -/
def Room (n N : ℕ) : Prop := (orderScale 4:ℝ)*(cube (N+n:ℕ))^2 ≤ (N+n:ℕ)

/-- This single-digit regime is uniform over all later starts. -/
theorem eventually_room : ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, Room n N := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (cube_room (orderScale 4))
  filter_upwards [eventually_ge_atTop m] with n hn
  exact fun N => hm (N+n) (by omega)

/-- Local order identities for the two denominators at a persistent
prime. The second identity records the exact loss at a central carry. -/
theorem persistent_orders {n N p : ℕ} (hn : 0<n) (hl : n≤N) (hr : Room n N)
    (h : p ∈ persistent n N) :
    (qmin n N).factorization p = 7 ∧
      (Q n).factorization p = 5*n.centralBinom.factorization p := by
  obtain ⟨hp,ho⟩ := mem_sdiff.mp h
  obtain ⟨hu,hpr⟩ := Nat.mem_primesLE.mp hp
  let _ : Fact p.Prime := ⟨hpr⟩
  rw [mem_union,not_or] at ho
  obtain ⟨hb,hs,hdn,hdN,hsmall⟩ := strip_data hn hl hr hpr ho.1
  have hc : n%p+N%p < p := by
    by_contra! hc
    apply ho.2
    have h0 : T n N ≠ 0 := Nat.choose_ne_zero (by omega)
    refine Nat.mem_primeFactors.mpr ⟨hpr,?_,h0⟩
    rw [dvd_iff_multiplicity_ne_zero h0,T,binom_value hs,ite_eq_left hc]
    exact one_ne_zero
  have hs' : 2*n < p*p := by omega
  constructor
  · obtain ⟨a,ha⟩ := qmin_attained hn N
    rw [← ha,q_moving]
    exact moving_order hn hdn hs' (by decide : 5<7)
      (moving_regular hl (by decide : 0<4) hb hs hu hdN hc (hsmall hu)) a
  · have hp' : 2<p := (show 2 ≤ orderScale 4 by decide).trans_lt hb
    have hq := double_order hn hdn hs'
    rw [← Q_twice,Nat.factorization_mul (by decide) (Q_pos hn).ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) hp'),
      zero_add] at hq
    exact hq

/-- The persistent and heavy contributions can be charged simultaneously. -/
theorem joint_weight {n N : ℕ} (hn : 0<n) (hl : n≤N) (hr : Room n N) :
    7*mass (persistent n N)+7*log (K0 n N) ≤ log (qmin n N) := by
  let S := persistent n N ∪ heavy n N
  have hd : Disjoint (persistent n N) (heavy n N) := by
    apply disjoint_left.mpr
    intro p hp hh
    exact (mem_sdiff.mp hp).2 (mem_union_right _ (heavy_carries hl hh))
  have hs := order_weight (qmin_pos hn N) S
  rw [K0_log,← mul_add,mass,mass,← sum_union hd,mul_sum]
  refine le_trans (sum_le_sum ?_) ((le_add_of_nonneg_right (mass_nonneg _)).trans hs)
  intro p hp
  apply mul_le_mul_of_nonneg_right _ (log_natCast_nonneg p)
  rcases mem_union.mp hp with hp | hp
  · rw [(persistent_orders hn hl hr hp).1]
    norm_num
  exact_mod_cast heavy_order hn hl hp

/-- Full no-carry weight, before the prime number theorem. -/
theorem persistent_mass {n N : ℕ} (hn : 0<n) (hl : n≤N) :
    theta (N+n:ℕ) - log (T n N) - stripCost 4*(cube (N+n:ℕ))^2 ≤
      mass (persistent n N) := by
  have hsub : (N+n).primesLE ⊆ persistent n N ∪
      (stripDiscard 4 n N ∪ (T n N).primeFactors) := by
    intro p hp
    by_cases h : p ∈ stripDiscard 4 n N ∪ (T n N).primeFactors
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
  have ht := mass_divisors (S:=(T n N).primeFactors)
    (show 0<T n N from Nat.choose_pos (by omega))
    (fun _ hp => Nat.prime_of_mem_primeFactors hp) (fun _ hp => (Nat.mem_primeFactors.mp hp).2.1)
  have h := (mass_union_le hsub).trans (add_le_add_right
    ((mass_union_le (Subset.refl _)).trans (add_le_add (strip_mass (by decide : 0<4) hn hl) ht)) _)
  have he : theta (N+n:ℕ) = mass (N+n).primesLE := theta_eq_sum_primesLE_log _
  linarith only [h,he]

/-- Horizontal lower bound with an exact heavy-prime supplement
and a finite cube-scale error. -/
theorem horizontal_finite {n N : ℕ} (hn : 0<n) (hl : n≤N) (hr : Room n N) :
    7*(theta (N+n:ℕ) - log (T n N) - stripCost 4*(cube (N+n:ℕ))^2) +
      7*log (K0 n N) ≤ log (qmin n N) := by
  linarith only [persistent_mass hn hl,joint_weight hn hl hr]

end OddZeta.Search

#lint+ docBlameThm

