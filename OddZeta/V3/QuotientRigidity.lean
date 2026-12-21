module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientApplications
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientRigidity · v3.0.0

Stronger finiteness for the original lists when the circle order
is at least four. No restrictions are imposed on the degrees of
either polynomial, or on the growth of the origin and step.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window

open Polynomial Finset Filter Topology EulerWindow

variable {ι τ F : Type} [Field F] [CharZero F] [Algebra F ℂ]
  {S : Finset ι} {r d : ι → ℕ} {x : ι → ℚ} {s n b h : ℕ}


variable [Algebra.IsAlgebraic ℚ F]

/-- Finitely many successful pairs at R for a fixed algebraic multiplier
and positive rational points. -/
theorem finite_points {I : Finset ℚ} {d : ℚ → ℕ}
    (hs : 4 ≤ s) (hne : I.Nonempty) (hx : ∀ x ∈ I, 0 < x)
    (hx' : ∀ x ∈ I, x < 1) (hd : ∀ x ∈ I, 0 < d x) (hk : ∀ x ∈ I, d x ≤ s)
    (hz : AlgebraicIndependent ℚ (pointList s I d))
    (A B : F[X]) :
    Set.Finite {p : ℕ × ℕ | Recovers s I (fun _ => 1) d id A B (pointList s I d)
      p.1 p.2 (s + (∑ i ∈ I, d i) + 1)} := by
  have g := point_grid (s := s) (by omega) hne hx hx' hd hk
  apply (finite_point_windows (q := id) hs hne hx hx' (Set.injOn_id _) hd hk A B).subset
  rintro ⟨b,h⟩ hrec
  change Recovers _ _ _ _ _ _ _ _ b h _ at hrec
  have hf : Recovers s I (fun _ => 1) d id A B (pointList s I d)
      b h (Width s I (fun _ => 1) d) := by
    simpa only [Width,one_mul] using hrec
  exact hf.optimal g (listed_points ..) (hz.extendScalars F)

/-- Finitely many successful pairs at R for a fixed algebraic multiplier
and complete prime shift grids, including even orbit lengths. -/
theorem finite_shifts {S : Finset ℕ} {r d N : ℕ → ℕ}
    (hs : 4 ≤ s) (hne : S.Nonempty) (hp : ∀ i ∈ S, Nat.Prime i)
    (hn : ∀ i ∈ S, 0 < N i) (hr : ∀ i ∈ S, 0 < r i)
    (hd : ∀ i ∈ S, 0 < d i) (hk : ∀ i ∈ S, d i ≤ s)
    (hz : AlgebraicIndependent ℚ (shiftList s S r d (primePoint ℚ N)))
    (A B : F[X]) :
    Set.Finite {p : ℕ × ℕ | Recovers s S r d (primePoint ℚ N) A B
      (shiftList s S r d (primePoint ℚ N)) p.1 p.2 (Width s S r d)} := by
  have g := shift_grid (s := s) (by omega) hne hp hn hr hd hk
  apply (finite_prime_windows hs hne hp hn hr hd hk A B).subset
  rintro ⟨b,h⟩ hrec
  change Recovers _ _ _ _ _ _ _ _ b h _ at hrec
  have he : (fun i => (primePoint ℚ N i : F)) = primePoint F N := by
    funext i
    simp [primePoint]
  rw [← he]
  exact hrec.optimal g (listed_shifts ..) (hz.extendScalars F)


end OddZeta.V3.Quotient.Window

#lint+ docBlameThm
