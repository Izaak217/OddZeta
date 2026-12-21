module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientBridge
public import OddZeta.V3.QuotientRowFilter
public import OddZeta.V3.QuotientSelectorGrid
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientLower · v3.0.0

The fixed-multiplier lower bound in coefficient coordinates. This
part is independent of any arithmetic relations among numerical periods.
It excludes short extraction except at finitely many pairs, under full
rank on the interior target coordinates.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction

open Polynomial Finset

variable {ι : Type*} {S : Finset ι} {r d : ι → ℕ} {x : ι → ℂ} {s : ℕ}

/-- Candidate pairs attaining the short observation count with a given
pair of partial-fraction numerators. -/
def successes (S : Finset ι) (r d : ι → ℕ) (x : ι → ℂ) (s : ℕ) (U T : ℂ[X]) :
    Set (ℕ × ℕ) :=
  {p | Odd p.2 ∧ Detects (grid S r d x) T p.1 p.2 ∧
    Extracts (grid S r d x) U T s (s + ∑ i ∈ S, r i * d i) p.1 p.2}

/-- Every success yields the required short selecting congruence, with
one common source chosen independently of both b and h. -/
theorem forced_selectors (hs : 4 ≤ s) (hne : S.Nonempty)
    (hr : ∀ i ∈ S, 0 < r i) (hd : ∀ i ∈ S, 0 < d i) (hx : ∀ i ∈ S, x i ≠ 0)
    (hsep : ∀ h, 0 < h → Separated S r x h) (U : ℂ[X]) :
    ∃ D : Source ℂ, ∀ T : ℂ[X], successes S r d x s U T ⊆
      {p : ℕ × ℕ | Odd p.2 ∧ Selects D s (p.1 + 1) p.2 (gridWeights S r d x p.2).reverse} := by
  obtain ⟨D, hD⟩ := source_exists Complex.I_sq hs U
  refine ⟨D, fun T => ?_⟩
  rintro ⟨b,h⟩ ⟨ho, ht, w, c, hrow, hzero⟩
  have hh : 0 < h := by obtain ⟨k, hk⟩ := ho; dsimp at hk; omega
  have hn : 0 < ∑ i ∈ S, r i * d i :=
    sum_pos (fun i hi => Nat.mul_pos (hr i hi) (hd i hi)) hne
  have hdiv := ht.divides hr hx hd hn hh (hsep h hh) w hzero
  have hmon : (gridWeights S r d x h).Monic := grid_monic hr d _
  obtain ⟨Q, hq, hw⟩ := row_factor hmon (s := s) (by rw [grid_order hr]) w hdiv
  exact ⟨ho, hD _ b h w c hrow _ Q hq hw⟩

/-- Distinct positive rational points stay distinct after taking positive powers. -/
theorem point_separated {q : ι → ℚ} (hx : ∀ i ∈ S, 0 < q i)
    (hinj : Set.InjOn q (S : Set ι)) (h : ℕ) (hh : 0 < h) :
    Separated S (fun _ => 1) (fun i => (q i : ℂ)) h := by
  intro i hi j hj hne he
  rw [pow_one, pow_one] at he
  change (q j : ℂ) ^ h = (q i : ℂ) ^ h at he
  have hu : q j ^ h = q i ^ h := by exact_mod_cast he
  exact hne (hinj hi hj ((pow_left_inj₀ (hx j hj).le (hx i hi).le hh.ne').mp hu).symm)

/-- Fixed complex multipliers can extract first beta from the short window,
while retaining all interior columns, for only finitely many odd progressions.
This version permits arbitrary positive rational points. -/
theorem finite_rational {q : ι → ℚ} (hs : 4 ≤ s) (hne : S.Nonempty)
    (hx : ∀ i ∈ S, 0 < q i) (hx' : ∀ i ∈ S, q i < 1) (hinj : Set.InjOn q (S : Set ι))
    (hd : ∀ i ∈ S, 0 < d i) (U T : ℂ[X]) :
    Set.Finite (successes S (fun _ => 1) d (fun i => (q i : ℂ)) s U T) := by
  have h0 : ∀ i ∈ S, (q i : ℂ) ≠ 0 := fun i hi => by exact_mod_cast (hx i hi).ne'
  obtain ⟨D, hD⟩ := forced_selectors hs hne (fun _ _ => Nat.zero_lt_one) hd h0
    (point_separated hx hinj) U
  exact (selectors_points D hs hne hx hx' hd).subset (hD T)

/-- Finiteness for the full prime grids. There is no parity restriction on
orbit lengths and no dependence of the exceptional set on a supplied step bound. -/
theorem finite_primes {S : Finset ℕ} {r d N : ℕ → ℕ} (hs : 4 ≤ s) (hne : S.Nonempty)
    (hp : ∀ i ∈ S, Nat.Prime i) (hn : ∀ i ∈ S, 0 < N i)
    (hr : ∀ i ∈ S, 0 < r i) (hd : ∀ i ∈ S, 0 < d i) (U T : ℂ[X]) :
    Set.Finite (successes S r d (primePoint ℂ N) s U T) := by
  obtain ⟨D, hD⟩ := forced_selectors hs hne hr hd (prime_ne_zero hp N)
    (fun _ hh => prime_separated hp hn hr hh) U
  exact (selectors_primes D hs hne hp hn hr hd).subset (hD T)

end OddZeta.V3.Quotient.Obstruction

#lint+ docBlameThm
