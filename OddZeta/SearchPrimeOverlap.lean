module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SearchPrimeMargin
/-! # OddZeta.SearchPrimeOverlap · v0.3.1 -/

@[expose] public section

namespace OddZeta.Search
open Finset Real

open Kernel Kernel.Den SingleRow Filter

/-- All primes entering the unnormalized weight n w from Appendix A,
before the cube-root cutoff or any other discarded prime. -/
noncomputable def overlap (n N : ℕ) : Finset ℕ :=
  (N+n).primesLE.filter fun p =>
    N+n<p*p ∧ ¬p ∣ n*N ∧ p≤2*(n%p) ∧ n%p+N%p<p

/-- Weight w on the original support of Appendix A. -/
noncomputable def w (n N : ℕ) : ℝ := mass (overlap n N)/n

/-- Exact identification of the overlap by the two binomial factors. -/
theorem overlap_iff {n N p : ℕ} (hl : n≤N) :
    p ∈ overlap n N ↔ p ∈ (N+n).primesLE ∧ N+n<p*p ∧ ¬p ∣ n*N ∧
      p ∈ n.centralBinom.primeFactors ∧ p ∉ (T n N).primeFactors := by
  rw [overlap,mem_filter]
  apply and_congr_right
  intro hp
  have hpr := Nat.prime_of_mem_primesLE hp
  let _ : Fact p.Prime := ⟨hpr⟩
  apply and_congr_right
  intro hs
  have hb := Nat.centralBinom_ne_zero n
  have ht : T n N ≠ 0 := Nat.choose_ne_zero (by omega)
  rw [Nat.mem_primeFactors,Nat.mem_primeFactors,
    dvd_iff_multiplicity_ne_zero hb,dvd_iff_multiplicity_ne_zero ht,
    central_value (show 2*n<p*p by omega),T,binom_value hs]
  simp only [T] at ht
  simp only [hpr,true_and]
  split <;> split <;> omega

/-- The exact loss used by the proof equals the stated prime support
with the discarded primes removed. -/
theorem overlap_retained {n N : ℕ} (hn : 0<n) (hl : n≤N) (hr : Room n N) :
    centralLoss n N = overlap n N \ stripDiscard 4 n N := by
  ext p
  rw [centralLoss,mem_inter,persistent,Finset.mem_sdiff,mem_union,not_or,Finset.mem_sdiff,
    overlap_iff hl]
  constructor
  · rintro ⟨⟨hp,hd,ht⟩,hb⟩
    have hpr := Nat.prime_of_mem_primesLE hp
    obtain ⟨_,hs,h₁,h₂,_⟩ := strip_data hn hl hr hpr hd
    exact ⟨⟨hp,hs,fun h => (hpr.dvd_mul.mp h).elim h₁ h₂,hb,ht⟩,hd⟩
  · rintro ⟨⟨hp,_,_,hb,ht⟩,hd⟩
    exact ⟨⟨hp,hd,ht⟩,hb⟩

/-- Explicit uniform cost of replacing the retained support by the full
weight n w. -/
theorem overlap_loss {n N : ℕ} (hn : 0<n) (hl : n≤N) (hr : Room n N) :
    0 ≤ (n:ℝ)*w n N - mass (centralLoss n N) ∧
      (n:ℝ)*w n N - mass (centralLoss n N) ≤ stripCost 4*(cube (N+n:ℕ))^2 := by
  rw [w,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'),overlap_retained hn hl hr]
  refine ⟨sub_nonneg.mpr (mass_mono sdiff_subset),sub_le_iff_le_add'.mpr ?_⟩
  refine le_trans (mass_union_le (S:=stripDiscard 4 n N) ?_)
    (add_le_add_right (strip_mass (by decide : 0<4) hn hl) _)
  intro p hp
  by_cases h : p ∈ stripDiscard 4 n N
  · exact mem_union_right _ h
  exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp,h⟩)

end OddZeta.Search

#lint+ docBlameThm

