module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientBounded
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientFiniteness · v3.0.0

Shift windows §4 and uniform quotients §5. Finiteness of pairs
(N,h) permitting a selecting row of degree at most d+s. The statement
is for a fixed source, without a priori bounds on the origin or step.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction

open Polynomial Finset

open Filter

variable {ι : Type*} [Fintype ι] {s : ℕ} {x : ι → ℚ} {r : ι → ℕ}

/-- Either an odd orbit can be separated, or all are even and one of
them can be separated with the extra jet. -/
def Separating (s : ℕ) (x : ι → ℚ) (r : ι → ℕ) : Prop :=
  (∃ k, Odd (r k) ∧ Triangular (s - 1) x r k) ∨
    ((∀ i, Even (r i)) ∧ ∃ k, 0 < r k ∧ Triangular s x r k)

/-- The selecting test with a fixed pair of phases. -/
def cell (D : Source ℂ) (s : ℕ) (x : ι → ℚ) (r : ι → ℕ) (b : ℂ)
    (χ : Bool → ℂ) (N h : ℕ) : Prop :=
  0 < h ∧ (∀ t, point D.a t ^ N = χ t) ∧ (∀ t, point D.a t ^ h = point b t) ∧
    Selects D s N h (product r (fun i => (x i : ℂ) ^ h))

/-- The fixed-phase test holds for only finitely many pairs. -/
theorem cell_finite (D : Source ℂ) (hs : 4 ≤ s) (hx : ∀ i, 0 < x i) (hx' : ∀ i, x i < 1)
    (hsep : Separating s x r) {b : ℂ} (hb : b ^ 2 = -1) (χ : Bool → ℂ) :
    Set.Finite {p : ℕ × ℕ | cell D s x r b χ p.1 p.2} := by
  classical
  apply finite_pairs _ (fun _ _ ht => ht.1)
  · intro N h ht
    exact no_escape r hx hx' hs (fun n => (ht n).1) hb (fun n => (ht n).2.1)
      (fun n => (ht n).2.2.1) (fun n => (ht n).2.2.2)
  intro N h ht hh hN
  rcases hsep with ⟨k, hk, htri⟩ | ⟨hr, k, hk, htri⟩
  · apply unbounded_odd hh hs hx htri hk (liftData_moving hN D.a hb χ (s - 1) D.A)
    filter_upwards with n
    obtain ⟨hp, hχ, hstep, he⟩ := ht n
    exact he.odd_data hs hp hb hχ hstep
  · apply unbounded_even hh hs hx htri (hr k) hk (liftData_moving hN D.a hb χ s D.A)
      (fixed D.a hb χ D.B)
    filter_upwards with n
    obtain ⟨hp, hχ, hstep, he⟩ := ht n
    obtain ⟨e, hne, hP⟩ := even_filter hx hx' hp hb hr
    exact he.even_data hs hp hb hχ hstep hne hP

/-- Powers of either circle node depend only on the exponent modulo four. -/
theorem phase_four {a : ℂ} (ha : a ^ 2 = -1) (N : ℕ) : a ^ N = a ^ (N % 4) := by
  have he : a ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, ha, neg_one_sq]
  calc
    a ^ N = a ^ (N % 4 + 4 * (N / 4)) := congrArg _ (Nat.mod_add_div N 4).symm
    _ = _ := by rw [pow_add, pow_mul, he, one_pow, mul_one]

/-- Odd powers of the two nodes preserve or interchange them. -/
theorem odd_phase {a : ℂ} (ha : a ^ 2 = -1) {h : ℕ} (hh : Odd h) :
    ∃ u, ∀ t, point a t ^ h = point (point a u) t := by
  have he : (a ^ h) ^ 2 = a ^ 2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, ha, hh.neg_one_pow]
  have hx : ∃ u, a ^ h = point a u := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hp|hp
    · exact ⟨true, hp⟩
    · exact ⟨false, hp⟩
  obtain ⟨u, hu⟩ := hx
  refine ⟨u, fun t => ?_⟩
  cases t <;> simp [point, hh.neg_pow, show a ^ h = _ from hu]

/-- All phases together still give just finitely many successes at the
short length. The source and filter parameters are fixed throughout. -/
theorem selectors_finite (D : Source ℂ) (hs : 4 ≤ s) (hx : ∀ i, 0 < x i)
    (hx' : ∀ i, x i < 1) (hsep : Separating s x r) :
    Set.Finite {p : ℕ × ℕ | Odd p.2 ∧
      Selects D s p.1 p.2 (product r (fun i => (x i : ℂ) ^ p.2))} := by
  let T := fun j : Fin 4 × Bool => {p : ℕ × ℕ |
    cell D s x r (point D.a j.2) (fun t => point D.a t ^ j.1.val) p.1 p.2}
  have hf : Set.Finite (⋃ j, T j) := Set.finite_iUnion fun j =>
    cell_finite D hs hx hx' hsep (point_sq D.sq j.2) _
  apply hf.subset
  rintro ⟨N,h⟩ ⟨ho, he⟩
  obtain ⟨u, hu⟩ := odd_phase D.sq ho
  have hp : 0 < h := by obtain ⟨k, hk⟩ := ho; dsimp at hk; omega
  exact Set.mem_iUnion.mpr ⟨(⟨N % 4, Nat.mod_lt _ (by decide)⟩, u), hp,
    fun t => phase_four (point_sq D.sq t) N, hu, he⟩

/-- Unconditional finiteness for the circle selection test on any nonempty
list of positive rational interior points. -/
theorem rational_selectors [Nonempty ι] (D : Source ℂ) (hs : 4 ≤ s)
    (hx : ∀ i, 0 < x i) (hx' : ∀ i, x i < 1) :
    Set.Finite {p : ℕ × ℕ | Odd p.2 ∧
      Selects D s p.1 p.2 (product (fun _ => 1) (fun i => (x i : ℂ) ^ p.2))} := by
  obtain ⟨k, _, hk⟩ := exists_max_image univ x univ_nonempty
  exact selectors_finite D hs hx hx' (.inl ⟨k, odd_one,
    rational_triangular hx (hx' k) (fun i => hk i (mem_univ _))⟩)

end OddZeta.V3.Quotient.Obstruction

#lint+ docBlameThm
