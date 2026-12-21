module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientApplications
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientInfinite · v3.0.0

Necessity of the arithmetic condition when rational functions can
use any finite subset of the full infinite progression. Sufficiency
already follows from the first R samples.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window

open Polynomial Finset Filter Topology EulerWindow

variable {ι τ F : Type} [Field F] [CharZero F] [Algebra F ℂ]
  {S : Finset ι} {r d : ι → ℕ} {x : ι → ℚ} {s n b h : ℕ}


open IntermediateField

variable [Algebra.IsAlgebraic ℚ F]

/-- The entire progression supplies the list exactly at admissible
steps. The coefficient field may contain arbitrary algebraic constants. -/
theorem Listed.infinite [Fintype τ] {z : τ → ℂ} (l : Listed s S r d x z)
    (g : Regular s S r d x) (hz : AlgebraicIndependent ℚ z)
    (F : Type) [Field F] [CharZero F] [Algebra F ℂ] [Algebra.IsAlgebraic ℚ F]
    (A : ℚ[X]) (b h : ℕ) :
    (∃ (B : F[X]) (V : ℕ → ℂ), InfiniteSamples s S r d (fun i => (x i : F))
      (A.map (algebraMap ℚ F)) B b h V ∧ ∀ i, z i ∈ adjoin F (Set.range V)) ↔
      h.Coprime (2 * ∏ i ∈ S, r i) := by
  constructor
  · rintro ⟨B,V,hV,hm⟩
    exact l.necessary g (hz.extendScalars F) hV hm
  intro hh
  obtain ⟨B,_,hrec⟩ := l.single_upper g F A b hh le_rfl
  exact ⟨_,hrec.extend g⟩

/-- At positive rational points an even step fails even on the entire
progression. Every positive odd step works. -/
theorem infinite_points {I : Finset ℚ} {d : ℚ → ℕ}
    (hs : 1 < s) (hne : I.Nonempty) (hx : ∀ x ∈ I, 0 < x)
    (hx' : ∀ x ∈ I, x < 1) (hd : ∀ x ∈ I, 0 < d x) (hk : ∀ x ∈ I, d x ≤ s)
    (hz : AlgebraicIndependent ℚ (pointList s I d))
    (A : ℚ[X]) (b h : ℕ) :
    (∃ (B : F[X]) (V : ℕ → ℂ), InfiniteSamples s I (fun _ => 1) d (fun i => (i : F))
      (A.map (algebraMap ℚ F)) B b h V ∧
      ∀ i, pointList s I d i ∈ adjoin F (Set.range V)) ↔ Odd h := by
  simpa only [id_eq,Finset.prod_const_one,mul_one,Nat.coprime_two_right] using
    (listed_points s I d).infinite (point_grid hs hne hx hx' hd hk) hz F A b h

/-- Complete grids allow exactly the steps coprime to twice the product
of all orbit lengths, even with the full infinite progression available. -/
theorem infinite_shifts {S : Finset ℕ} {r d N : ℕ → ℕ}
    (hs : 1 < s) (hne : S.Nonempty) (hp : ∀ i ∈ S, Nat.Prime i)
    (hn : ∀ i ∈ S, 0 < N i) (hr : ∀ i ∈ S, 0 < r i)
    (hd : ∀ i ∈ S, 0 < d i) (hk : ∀ i ∈ S, d i ≤ s)
    (hz : AlgebraicIndependent ℚ (shiftList s S r d (primePoint ℚ N)))
    (A : ℚ[X]) (b h : ℕ) :
    (∃ (B : F[X]) (V : ℕ → ℂ), InfiniteSamples s S r d (primePoint F N)
      (A.map (algebraMap ℚ F)) B b h V ∧
      ∀ i, shiftList s S r d (primePoint ℚ N) i ∈ adjoin F (Set.range V)) ↔
      h.Coprime (2 * ∏ i ∈ S, r i) := by
  have he : (fun i => (primePoint ℚ N i : F)) = primePoint F N := by
    funext i
    simp [primePoint]
  rw [← he]
  exact (listed_shifts s S r d (primePoint ℚ N)).infinite
    (shift_grid hs hne hp hn hr hd hk) hz F A b h


end OddZeta.V3.Quotient.Window

#lint+ docBlameThm
