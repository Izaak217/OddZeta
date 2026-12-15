module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SearchPrimeBoxMass
public import OddZeta.SearchPrimeBoxCost
public import OddZeta.SearchPrimeLimit
/-! # OddZeta.SearchPrimeBox · v0.3.1 -/

@[expose] public section

namespace OddZeta.Search
open Finset Real

open SingleRow Filter

/-- Deleting all heavy primes loses at most the full logarithmic
mass of K₀, with no independence assumption on the prime sets. -/
theorem retained_mass (b : Box) (n N : ℕ) :
    log (modulus b.primes) ≤ log (modulus (b.primes \ heavy n N)) + log (K0 n N) := by
  rw [modulus_log (Box.prime b),modulus_log (fun p h => Box.prime b p
    (Finset.mem_sdiff.mp h).1),K0_log]
  apply mass_union_le
  intro p hp
  by_cases h : p ∈ heavy n N
  · exact mem_union_right _ h
  exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp,h⟩)

/-- Finite numerical margin for recovering the exact rational vector from
the retained part of the modulus. -/
theorem recovery_finite {b : Box} {n N : ℕ} (hn : 100≤n) (hb : b.Valid)
    (hm : |log (modulus b.primes)-n| ≤ 1/20*n) (hh : log b.height ≤ 1/20*n)
    (hk : 7*log (K0 n N) < 3*n) :
    4*(modulus b.primes:ℤ)*b.height < (modulus (b.primes \ heavy n N):ℤ)^2 := by
  have h₁ := modulus_pos (Box.prime b)
  have h₂ : 0 < modulus (b.primes \ heavy n N) :=
    modulus_pos fun p h => Box.prime b p (Finset.mem_sdiff.mp h).1
  have h₃ := Box.height_pos hb
  have h : 4*(modulus b.primes:ℝ)*b.height < (modulus (b.primes \ heavy n N):ℝ)^2 := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
      log_pow,Nat.cast_ofNat]
    have h₄ : (100:ℝ)≤n := by exact_mod_cast hn
    have h₅ : log 4 + log b.height + 2*log (K0 n N) < log (modulus b.primes) := by
      linarith only [(abs_le.mp hm).1,hh,hk,h₄,log_le_self (by norm_num : (0:ℝ) ≤ 4)]
    linarith only [h₅,retained_mass b n N]
  exact_mod_cast h

/-- All sufficiently small relative box widths admit simultaneous recovery
at every listed point. The same threshold works over the full dyadic block. -/
theorem recovery_margin :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ X : ℕ in atTop, ∀ b : Box, b.Valid → (b.span:ℝ) ≤ δ*X →
      ∀ n N : ℕ, X≤n → n<2*X → b.admissible n N = true →
        4*(modulus b.primes:ℤ)*b.height < (modulus (b.primes \ heavy n N):ℤ)^2 := by
  obtain ⟨d,hd,h⟩ := box_mass_small (by norm_num : (0:ℝ)<1/20)
  obtain ⟨e,he,h'⟩ := box_height_small (by norm_num : (0:ℝ)<1/20)
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (h.and (h'.and heavy_bound))
  refine ⟨min d e,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop Y,eventually_ge_atTop (100:ℕ)] with X hX hlarge
  intro b hb hs n N hn _ ha
  obtain ⟨⟨hi,hl,hu⟩,hq⟩ := (b.admissible_iff n N).mp ha
  obtain ⟨hM,hH,hK⟩ := hY n (hX.trans hn)
  have hs' := hs.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by positivity))
  exact recovery_finite (hlarge.trans hn) hb
    (hM N hl hu b hb hi (hs'.trans (mul_le_mul_of_nonneg_right
      (min_le_left _ _) (Nat.cast_nonneg _))))
    (hH N hu b hb hi (hs'.trans (mul_le_mul_of_nonneg_right
      (min_le_right _ _) (Nat.cast_nonneg _)))) (hK N hl hu hq)

end OddZeta.Search

#lint+ docBlameThm

