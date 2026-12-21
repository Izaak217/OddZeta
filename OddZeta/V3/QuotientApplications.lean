module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientCounts
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientApplications · v3.0.0

Sharp rational recovery from a prescribed progression and from all
admissible progressions. The hypotheses of independence name exactly
the conductor-four, Tate, and interior entries of the two lists.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window

open Polynomial Finset Filter Topology EulerWindow

variable {ι τ F : Type} [Field F] [CharZero F] [Algebra F ℂ]
  {S : Finset ι} {r d : ι → ℕ} {x : ι → ℚ} {s n b h : ℕ}


/-- Every point in the positive rational interval is regular, with
no step condition beyond oddness. -/
theorem point_grid {I : Finset ℚ} {d : ℚ → ℕ}
    (hs : 1 < s) (hne : I.Nonempty) (hx : ∀ x ∈ I, 0 < x)
    (hx' : ∀ x ∈ I, x < 1) (hd : ∀ x ∈ I, 0 < d x) (hk : ∀ x ∈ I, d x ≤ s) :
    Regular s I (fun _ => 1) d id := by
  refine ⟨hs,hne,fun _ _ => by decide,hd,hk,fun i hi => (hx i hi).ne',?_,?_⟩
  · intro i hi
    rw [id_eq, Complex.norm_ratCast, abs_of_pos (by exact_mod_cast hx i hi : (0 : ℝ) < i)]
    exact_mod_cast hx' i hi
  intro h hh
  exact points_separated hx (((step_iff I (fun _ => 1) h).mp hh).1.pos)

/-- Reciprocal prime powers give a regular collection of shift grids,
with both odd and even orbit lengths allowed. -/
theorem shift_grid {S : Finset ℕ} {r d N : ℕ → ℕ}
    (hs : 1 < s) (hne : S.Nonempty) (hp : ∀ i ∈ S, Nat.Prime i)
    (hn : ∀ i ∈ S, 0 < N i) (hr : ∀ i ∈ S, 0 < r i)
    (hd : ∀ i ∈ S, 0 < d i) (hk : ∀ i ∈ S, d i ≤ s) :
    Regular s S r d (primePoint ℚ N) := by
  refine ⟨hs,hne,hr,hd,hk,prime_ne_zero hp N,?_,?_⟩
  · intro i hi
    simpa [primePoint] using prime_disk (hp i hi) (hn i hi)
  intro h hh
  exact prime_separated hp hn hr (((step_iff S r h).mp hh).1.pos)

variable [Algebra.IsAlgebraic ℚ F]

/-- Exact count for a prescribed origin and step at positive rational points. -/
theorem single_points {I : Finset ℚ} {d : ℚ → ℕ}
    (hs : 1 < s) (hne : I.Nonempty) (hx : ∀ x ∈ I, 0 < x)
    (hx' : ∀ x ∈ I, x < 1) (hd : ∀ x ∈ I, 0 < d x) (hk : ∀ x ∈ I, d x ≤ s)
    (hz : AlgebraicIndependent ℚ (pointList s I d)) (A : ℚ[X]) (b h n : ℕ) :
    (∃ B : F[X], Recovers s I (fun _ => 1) d id (A.map (algebraMap ℚ F)) B
        (pointList s I d) b h n) ↔
      Odd h ∧ s + (∑ x ∈ I, d x) + 1 ≤ n := by
  simpa only [Finset.prod_const_one, mul_one, Nat.coprime_two_right, Width, one_mul]
    using (listed_points s I d).single (point_grid hs hne hx hx' hd hk) hz F A b h n

/-- Exact count for one numerator at all admissible progressions
through positive rational points. The left side permits arbitrary numerator degree. -/
theorem uniform_points_iff {I : Finset ℚ} {d : ℚ → ℕ}
    (hs : 1 < s) (hne : I.Nonempty) (hx : ∀ x ∈ I, 0 < x)
    (hx' : ∀ x ∈ I, x < 1) (hd : ∀ x ∈ I, 0 < d x) (hk : ∀ x ∈ I, d x ≤ s)
    (hz : AlgebraicIndependent ℚ (pointList s I d)) (A : ℚ[X]) (n : ℕ) :
    (∃ B : F[X], ∀ b h : ℕ, Odd h →
      Recovers s I (fun _ => 1) d id (A.map (algebraMap ℚ F)) B
        (pointList s I d) b h n) ↔
      s + (∑ x ∈ I, d x) + 2 ≤ n := by
  simpa only [Finset.prod_const_one, mul_one, Nat.coprime_two_right, Width, one_mul]
    using (listed_points s I d).uniform (point_grid hs hne hx hx' hd hk) hz F A n

/-- Exact count for a prescribed origin and step at prime shift grids. -/
theorem single_shifts {S : Finset ℕ} {r d N : ℕ → ℕ}
    (hs : 1 < s) (hne : S.Nonempty) (hp : ∀ i ∈ S, Nat.Prime i)
    (hn : ∀ i ∈ S, 0 < N i) (hr : ∀ i ∈ S, 0 < r i)
    (hd : ∀ i ∈ S, 0 < d i) (hk : ∀ i ∈ S, d i ≤ s)
    (hz : AlgebraicIndependent ℚ (shiftList s S r d (primePoint ℚ N))) (A : ℚ[X]) (b h n : ℕ) :
    (∃ B : F[X], Recovers s S r d (primePoint ℚ N) (A.map (algebraMap ℚ F)) B
        (shiftList s S r d (primePoint ℚ N)) b h n) ↔
      h.Coprime (2 * ∏ i ∈ S, r i) ∧ s + (∑ i ∈ S, r i * d i) + 1 ≤ n := by
  exact (listed_shifts s S r d (primePoint ℚ N)).single (shift_grid hs hne hp hn hr hd hk) hz F A b h n

/-- Exact count for one numerator at all admissible progressions
for complete prime shift grids. The left side permits arbitrary numerator degree. -/
theorem uniform_shifts_iff {S : Finset ℕ} {r d N : ℕ → ℕ}
    (hs : 1 < s) (hne : S.Nonempty) (hp : ∀ i ∈ S, Nat.Prime i)
    (hn : ∀ i ∈ S, 0 < N i) (hr : ∀ i ∈ S, 0 < r i)
    (hd : ∀ i ∈ S, 0 < d i) (hk : ∀ i ∈ S, d i ≤ s)
    (hz : AlgebraicIndependent ℚ (shiftList s S r d (primePoint ℚ N))) (A : ℚ[X]) (n : ℕ) :
    (∃ B : F[X], ∀ b h : ℕ, h.Coprime (2 * ∏ i ∈ S, r i) →
      Recovers s S r d (primePoint ℚ N) (A.map (algebraMap ℚ F)) B
        (shiftList s S r d (primePoint ℚ N)) b h n) ↔
      s + (∑ i ∈ S, r i * d i) + 2 ≤ n := by
  exact (listed_shifts s S r d (primePoint ℚ N)).uniform (shift_grid hs hne hp hn hr hd hk) hz F A n



end OddZeta.V3.Quotient.Window

#lint+ docBlameThm
