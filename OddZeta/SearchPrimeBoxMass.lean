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
public import OddZeta.SearchBox
public import OddZeta.SearchCRT
/-! # OddZeta.SearchPrimeBoxMass · v0.3.1 -/

@[expose] public section

namespace OddZeta.Search
open Finset Real

open SingleRow Chebyshev Filter

/-- Logarithm of the reconstruction modulus. -/
theorem modulus_log {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime) :
    log (modulus S) = mass S := by
  rw [modulus,Nat.cast_prod,log_prod (fun p h => Nat.cast_ne_zero.mpr (hp p h).ne_zero)]
  rfl

/-- Half-open prime intervals at natural endpoints. -/
theorem natBand_mem {u v p : ℕ} :
    p ∈ primeBand u v ↔ u<p ∧ p≤v ∧ p.Prime := by
  rw [primeBand_mem (by positivity) (by positivity)]
  norm_cast

/-- The modulus interval before deleting the possible central transition. -/
noncomputable def coreBand (b : Box) :=
  primeBand (max b.hi b.right:ℕ) (b.lo+b.left-1:ℕ)

/-- Complete central transition interval, including both endpoints. -/
noncomputable def transition (b : Box) :=
  primeBand (2*b.lo-1:ℕ) (2*b.hi:ℕ)

/-- Exact identification of the selected band as a set difference. -/
theorem box_primes (b : Box) (hb : b.Valid) :
    b.primes = coreBand b \ transition b := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hb
  ext p
  rw [Box.mem_primes,Finset.mem_sdiff,coreBand,transition,natBand_mem,natBand_mem]
  rw [max_lt_iff,show p ≤ b.lo+b.left-1 ↔ p < b.lo+b.left by omega,
    show 2*b.lo-1 < p ↔ 2*b.lo ≤ p by omega]
  by_cases hp : p.Prime <;> simp [hp,and_assoc]

/-- Bounds on both endpoints of the prime band and the excluded interval.
All endpoints are inside the range of the uniform weak PNT estimate. -/
theorem box_geometry {b : Box} {n N : ℕ} (hn : 8≤n) (hl : n≤N) (hu : N<3*n)
    (hi : b.Inside n N) (hs : 16*b.span ≤ n) :
    let a := max b.hi b.right
    let d := b.lo+b.left-1
    let u := 2*b.lo-1
    let v := 2*b.hi
    n≤4*a ∧ a≤d ∧ d≤5*n ∧ n≤4*u ∧ u≤v ∧ v≤5*n ∧
    d≤n+a ∧ n+a≤d+2*b.span+1 ∧ v≤u+2*b.span+1 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hi
  unfold Box.span at hs ⊢
  dsimp only
  omega

/-- Exact comparison between the selected prime mass and n, using
the span and the four individual errors in theta. -/
theorem box_mass_finite {b : Box} {n N : ℕ} {ε : ℝ}
    (hn : 8≤n) (hl : n≤N) (hu : N<3*n) (hb : b.Valid)
    (hi : b.Inside n N) (hs : 16*b.span ≤ n)
    (hθ : ∀ x : ℝ, (n:ℝ) ≤ 4*x → x ≤ 5*n → |theta x-x| ≤ ε*n) :
    |log (modulus b.primes) - n| ≤ 4*b.span+2+4*ε*n := by
  let a := max b.hi b.right
  let d := b.lo+b.left-1
  let u := 2*b.lo-1
  let v := 2*b.hi
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := box_geometry hn hl hu hi hs
  have hA := abs_le.mp (hθ a (by exact_mod_cast h₁) (by exact_mod_cast h₂.trans h₃))
  have hD := abs_le.mp (hθ d (by exact_mod_cast (h₁.trans (Nat.mul_le_mul_left 4 h₂)))
    (by exact_mod_cast h₃))
  have hU := abs_le.mp (hθ u (by exact_mod_cast h₄) (by exact_mod_cast h₅.trans h₆))
  have hV := abs_le.mp (hθ v (by exact_mod_cast (h₄.trans (Nat.mul_le_mul_left 4 h₅)))
    (by exact_mod_cast h₆))
  have h₇' : (d:ℝ) ≤ n+a := by exact_mod_cast h₇
  have h₈' : (n:ℝ)+a ≤ d+2*b.span+1 := by exact_mod_cast h₈
  have h₉' : (v:ℝ) ≤ u+2*b.span+1 := by exact_mod_cast h₉
  have hlo : mass (coreBand b) ≤ mass b.primes + mass (transition b) := by
    apply mass_union_le
    rw [box_primes b hb]
    exact fun p hp => by
      by_cases h : p ∈ transition b
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
  have hhi : mass b.primes ≤ mass (coreBand b) := by
    rw [box_primes b hb]
    exact mass_mono sdiff_subset
  have he₁ : mass (coreBand b) = theta d - theta a :=
    primeBand_mass (Nat.cast_le.mpr h₂)
  have he₂ : mass (transition b) = theta v - theta u :=
    primeBand_mass (Nat.cast_le.mpr h₅)
  rw [modulus_log (Box.prime b)]
  apply abs_le.mpr
  constructor <;> linarith only [h₇',h₈',h₉',hlo,hhi,he₁,he₂,hA.1,hA.2,hD.1,hD.2,
    hV.2,hU.1,Nat.cast_nonneg (α:=ℝ) b.span]

/-- The modulus has logarithm n+o(n) uniformly as the relative span
decreases. No prime counting estimate on shrinking intervals is required. -/
theorem box_mass_small {ε : ℝ} (he : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n≤N → N<3*n → ∀ b : Box, b.Valid →
      b.Inside n N → (b.span:ℝ) ≤ δ*n → |log (modulus b.primes)-n| ≤ ε*n := by
  refine ⟨min (1/16) (ε/16),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (8:ℕ),theta_window (show 0<ε/16 by positivity),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (4/ε))]
    with n hn hθ hlarge
  intro N hl hu b hb hi hs
  have h₁ := hs.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
    (Nat.cast_nonneg (α:=ℝ) n))
  have h₂ := hs.trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
    (Nat.cast_nonneg (α:=ℝ) n))
  have h : 16*b.span ≤ n := by
    exact_mod_cast (by linarith only [h₁] : 16*(b.span:ℝ)≤n)
  refine (box_mass_finite hn hl hu hb hi h hθ).trans ?_
  linarith only [h₂,(div_le_iff₀ he).mp hlarge]

end OddZeta.Search

#lint+ docBlameThm

