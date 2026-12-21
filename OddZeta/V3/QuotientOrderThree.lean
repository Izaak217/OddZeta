module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientCubicGrid
public import OddZeta.V3.QuotientRigidity
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientOrderThree · v3.0.0

At order three the stronger finiteness result holds for all
separated positive rational grids. This closes the gap between
the original order-four threshold and the weight-two exception.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window

open Polynomial Finset Filter Topology EulerWindow

variable {ι τ F : Type} [Field F] [CharZero F] [Algebra F ℂ]
  {S : Finset ι} {r d : ι → ℕ} {x : ι → ℚ} {s n b h : ℕ}


open Obstruction

/-- A fixed pair of multipliers attains R for only finitely many
progressions of a regular grid in order three. No restrictions on
the numerator degrees or the coefficient field are imposed. -/
theorem Listed.finite_third [Fintype τ] {z : τ → ℂ}
    (l : Listed 3 S r d x z) (g : Regular 3 S r d x)
    (hx : ∀ i ∈ S, 0 < x i) (hx' : ∀ i ∈ S, x i < 1)
    (hz : AlgebraicIndependent F z) (A B : F[X]) :
    Set.Finite {p : ℕ × ℕ | Recovers 3 S r d x A B z p.1 p.2 (Width 3 S r d)} := by
  have hf : Set.Finite (optimal 3 S r d (fun i => (x i : F)) A B) := by
    apply finite_optimal g.lengths (g.cast_nonzero F) (g.cast_original F)
      g.depth (g.cast_disk F) g.order _ A B
    rw [cast_grid]
    exact Cubic.finite_grid g.nonempty g.lengths g.positive hx hx' g.original
  apply hf.subset
  rintro ⟨b,h⟩ hrec
  change Recovers _ _ _ _ _ _ _ _ b h _ at hrec
  exact hrec.optimal g l hz

variable [Algebra.IsAlgebraic ℚ F]

/-- For ordinary rational points, the finiteness conclusion starts at
order three. -/
theorem finite_points_from_three {I : Finset ℚ} {d : ℚ → ℕ}
    (hs : 3 ≤ s) (hne : I.Nonempty) (hx : ∀ x ∈ I, 0 < x)
    (hx' : ∀ x ∈ I, x < 1) (hd : ∀ x ∈ I, 0 < d x) (hk : ∀ x ∈ I, d x ≤ s)
    (hz : AlgebraicIndependent ℚ (pointList s I d))
    (A B : F[X]) :
    Set.Finite {p : ℕ × ℕ | Recovers s I (fun _ => 1) d id A B (pointList s I d)
      p.1 p.2 (s + (∑ i ∈ I, d i) + 1)} := by
  by_cases he : s = 3
  · subst s
    simpa only [Width,one_mul] using (listed_points 3 I d).finite_third
      (point_grid (by decide) hne hx hx' hd hk) hx hx' (hz.extendScalars F) A B
  exact finite_points (by omega) hne hx hx' hd hk hz A B

/-- The same order-three threshold holds for full prime shift grids. -/
theorem finite_shifts_from_three {S : Finset ℕ} {r d N : ℕ → ℕ}
    (hs : 3 ≤ s) (hne : S.Nonempty) (hp : ∀ i ∈ S, Nat.Prime i)
    (hn : ∀ i ∈ S, 0 < N i) (hr : ∀ i ∈ S, 0 < r i)
    (hd : ∀ i ∈ S, 0 < d i) (hk : ∀ i ∈ S, d i ≤ s)
    (hz : AlgebraicIndependent ℚ (shiftList s S r d (primePoint ℚ N)))
    (A B : F[X]) :
    Set.Finite {p : ℕ × ℕ | Recovers s S r d (primePoint ℚ N) A B
      (shiftList s S r d (primePoint ℚ N)) p.1 p.2 (Width s S r d)} := by
  by_cases he : s = 3
  · subst s
    apply (listed_shifts ..).finite_third (shift_grid (by decide) hne hp hn hr hd hk)
      _ _ (hz.extendScalars F)
    · intro i hi
      unfold primePoint
      exact inv_pos.mpr (pow_pos (by exact_mod_cast (hp i hi).pos) _)
    intro i hi
    unfold primePoint
    exact inv_lt_one_of_one_lt₀
      (one_lt_pow₀ (by exact_mod_cast (hp i hi).one_lt) (hn i hi).ne')
  exact finite_shifts (by omega) hne hp hn hr hd hk hz A B


end OddZeta.V3.Quotient.Window

#lint+ docBlameThm
