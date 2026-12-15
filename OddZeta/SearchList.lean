module

import Batteries.Tactic.Lint
public import OddZeta.SearchDenominator
public import OddZeta.SearchPrimeBox
public import OddZeta.SearchAnchor
public import OddZeta.SearchIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchList · v0.3.1

Final dyadic denominator-list results and the two independent correction candidates of Appendix A.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

open Filter

/-- One positive constant works on every sufficiently large dyadic block. -/
theorem eventual_blockMargin : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop, blockMargin δ X := by
  obtain ⟨δ,hδ,hm⟩ := recovery_margin
  exact ⟨δ,hδ,hm⟩

/-- Eventual exactness of the executable denominator search, including
points of equality at the rational ceiling. -/
theorem denominator_spec :
    ∀ᶠ X : ℕ in atTop, ∀ n N : ℕ, (n,N) ∈ denominatorList X ↔
      X ≤ n ∧ n < 2*X ∧ n ≤ N ∧ N < 3*n ∧ (qmin n N:ℚ) ≤ limit n N := by
  obtain ⟨δ,hδ,hm⟩ := eventual_blockMargin
  filter_upwards [eventually_ge_atTop (7:ℕ),hm,tiles_small hδ] with X hx ht hs
  exact fun _ _ => ⟨denominator_sound,denominator_complete hx ht hs⟩

/-- Distinct points of the computed list have linear Manhattan separation. -/
theorem separation : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop,
    ∀ a ∈ denominatorList X, ∀ b ∈ denominatorList X, a ≠ b →
      δ*X < (Nat.dist a.1 b.1:ℝ) + Nat.dist a.2 b.2 := by
  obtain ⟨δ,hδ,hm⟩ := eventual_blockMargin
  refine ⟨δ,hδ,?_⟩
  filter_upwards [eventually_ge_atTop (7:ℕ),hm] with X hx ht
  exact fun _ ha _ hb hne => block_separation hx ht ha hb hne

/-- Absolute bound on the number of denominator points returned per block. -/
theorem denominator_card : ∃ K : ℕ,
    ∀ᶠ X : ℕ in atTop, (denominatorList X).card ≤ K := by
  obtain ⟨δ,hδ,hs⟩ := separation
  obtain ⟨L,hL⟩ := exists_nat_gt (2/δ)
  have hl : 0 < L := by exact_mod_cast (by positivity : (0:ℝ) < 2/δ).trans hL
  have ht : 2 < δ*(L:ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hL
  refine ⟨12*L^2,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),hs] with X hx ha
  exact packing hx hl ht ha

/-- The same separation for the mathematical set of points, independent
of the particular bisection implementation. -/
theorem true_separation : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop, ∀ n N m M : ℕ,
    X ≤ n → n < 2*X → n ≤ N → N < 3*n → (qmin n N:ℚ) ≤ limit n N →
    X ≤ m → m < 2*X → m ≤ M → M < 3*m → (qmin m M:ℚ) ≤ limit m M →
    (n,N) ≠ (m,M) → δ*X < (Nat.dist n m:ℝ) + Nat.dist N M := by
  obtain ⟨δ,hδ,hs⟩ := separation
  refine ⟨δ,hδ,?_⟩
  filter_upwards [denominator_spec,hs] with X hd ht
  intro n N m M hn h₁ h₂ h₃ h₄ hm h₅ h₆ h₇ h₈ hne
  exact ht _ ((hd n N).mpr ⟨hn,h₁,h₂,h₃,h₄⟩) _
    ((hd m M).mpr ⟨hm,h₅,h₆,h₇,h₈⟩) hne

end OddZeta.Search

#lint+ docBlameThm
