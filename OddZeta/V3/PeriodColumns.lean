module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodBasis
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Fintype.Sigma



/-! # The full dual of the marked symmetric powers · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Period

open Elliptic Polynomial Finset

variable {K : Type} [Field K]

/-- A polynomial table has spanning translates exactly when it separates
coefficients. The test variable need not be a finite type. -/
theorem total_iff {X A : Type} [Fintype A] (v : X → A → K) :
    Submodule.span K (Set.range v) = ⊤ ↔
      ∀ c : A → K, (∀ x, (∑ a, c a * v x a) = 0) → ∀ a, c a = 0 := by
  let f : A → X → K := fun a x => v x a
  change Submodule.span K (Set.range (flip f)) = ⊤ ↔ _
  rw [span_flip_eq_top_iff_linearIndependent, Fintype.linearIndependent_iff]
  simp only [funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, f]

/-- One homogeneous copy of each matrix row in each degree through N. -/
abbrev Slot (N : ℕ) := Σ n : Fin (N+1), Fin (n.val+1) × Fin (n.val+1)

/-- Joint coefficients of all the indicated powers on a marked matrix. -/
def columns (N : ℕ) (M : Mat K) (j : Slot N) : K :=
  harmonic j.1.val j.2.1.val j.2.2.val M

/-- Arbitrary coefficients indexed by the valid slots, extended by zero. -/
def zeroExtend {N : ℕ} (c : Slot N → K) (n b j : ℕ) : K :=
  if hn : n < N+1 then
    if hb : b < n+1 then
      if hj : j < n+1 then c ⟨⟨n,hn⟩, ⟨b,hb⟩, ⟨j,hj⟩⟩ else 0
    else 0
  else 0

/-- The table dot product in degree-first indexing. -/
theorem columns_sum (N : ℕ) (c : Slot N → K) (M : Mat K) :
    (∑ j, c j * columns N M j) = ∑ n ∈ range (N+1), level (zeroExtend c) n M := by
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun n _ => ?_
  rw [Fintype.sum_prod_type, level, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun b _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun j _ => by simp only [zeroExtend, columns, dite_eq_left n.isLt,
    dite_eq_left b.isLt, dite_eq_left j.isLt]

/-- All rows of all symmetric powers separate on determinant one. -/
theorem columns_total [CharZero K] [Infinite K] (N : ℕ) :
    Submodule.span K (Set.range fun M : {A : Mat K // det A = 1} =>
      columns N M.val) = ⊤ := by
  rw [total_iff]
  intro c hc i
  have h : ∀ M : Mat K, det M = 1 →
      (∑ n ∈ range (N+1), level (zeroExtend c) n M) = 0 :=
    fun M hM => (columns_sum N c M).symm.trans (hc ⟨M,hM⟩)
  simpa only [zeroExtend, dite_eq_left i.1.isLt, dite_eq_left i.2.1.isLt, dite_eq_left i.2.2.isLt] using
    all_coeff _ _ h _ _ _ (Nat.lt_succ_iff.mp i.1.isLt)
      (Nat.lt_succ_iff.mp i.2.1.isLt) (Nat.lt_succ_iff.mp i.2.2.isLt)

/-- The affine version of the same one-factor separation. -/
theorem affine_total [Infinite K] (N : ℕ) :
    Submodule.span K (Set.range fun x : K => fun i : Fin (N+1) => x^i.val) = ⊤ := by
  rw [total_iff]
  intro c hc i
  let a : ℕ → K := fun j => if h : j < N+1 then c ⟨j,h⟩ else 0
  have h (x : K) : (∑ j ∈ range (N+1), a j * x^j) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa only [a, dite_eq_left (Fin.isLt _)] using hc x
  simpa only [a, dite_eq_left i.isLt] using coeff_vanish a N h i.val (Nat.lt_succ_iff.mp i.isLt)

end OddZeta.V3.Period

#lint+ docBlameThm
