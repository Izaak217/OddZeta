module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodEvaluation
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.Algebra.MvPolynomial.Funext

import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The independent coordinates on the determinant chart · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Period


open Elliptic Finset
variable {F K I A T : Type} [Field F] [Field K] [Algebra F K] [Fintype I] [Fintype A]

open MvPolynomial

/-- A nonzero relation on three selected entries and the affine coordinates
would specialize to zero on the full open determinant chart. -/
theorem independent [CharZero F] [Infinite F] (M : I → Mat K) (x : A → K) (δ : I → F)
    (hd : ∀ i, det (M i) = algebraMap F K (δ i))
    (hi : LinearIndependent F (table M x)) :
    AlgebraicIndependent F (retained M x) := by
  rw [algebraicIndependent_iff]
  intro p hp
  apply MvPolynomial.funext_set (fun _ => ({0} : Set F)ᶜ)
    (fun _ => (Set.finite_singleton _).infinite_compl)
  intro y hy
  let z := (algebraMap F K) ∘ y
  let a := fun i => z (.inl i)
  let b := fun i => z (.inr (.inl i))
  let c := fun i => z (.inr (.inr (.inl i)))
  let N : I → Mat K := fun i =>
    ((a i, c i), (b i, (algebraMap F K (δ i) + b i * c i) / a i))
  let u := fun j => z (.inr (.inr (.inr j)))
  have hn (i) : det (N i) = algebraMap F K (δ i) := by
    have ha : a i ≠ 0 := (map_ne_zero_iff (algebraMap F K)
      (algebraMap F K).injective).mpr (hy (.inl i) trivial)
    change a i * ((_ + b i * c i) / a i) - b i * c i = _
    field_simp
    ring
  let Ms : Bool → I → Mat K := fun t => if t then N else M
  let xs : Bool → A → K := fun t => if t then u else x
  have hs (t i) : det (Ms t i) = algebraMap F K (δ i) := by
    cases t
    · exact hd i
    · exact hn i
  have hm : aeval (retained N u) p = 0 := move Ms xs δ hs false hi p hp true
  have he : retained N u = z := by
    funext j
    rcases j with i|i|i|j <;> rfl
  rw [he] at hm
  rw [map_zero, ← aeval_eq_eval]
  apply (algebraMap F K).injective
  rw [map_zero]
  exact (comp_aeval_apply y (Algebra.ofId F K) p).trans hm

end OddZeta.V3.Period

#lint+ docBlameThm
