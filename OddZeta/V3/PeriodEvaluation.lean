module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodMultipliers
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

import Mathlib.Tactic.Convert

/-! # Transport of polynomial identities with the determinant fixed · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Period


open Elliptic Finset
variable {F K I A T : Type} [Field F] [Field K] [Algebra F K] [Fintype I] [Fintype A]

open MvPolynomial

/-- Evaluation inside the span is detected by one fibre if the entries
there are linearly independent over the preceding coefficient field. -/
theorem vanishing {M : T → I → Mat K} {x : T → A → K} (o : T)
    (hi : LinearIndependent F (table (M o) (x o)))
    {z : T → K} (hz : z ∈ entries F M x) (h : z o = 0) : z = 0 := by
  unfold entries at hz
  rw [← Finsupp.range_linearCombination] at hz
  obtain ⟨c,rfl⟩ := hz
  let φ : (T → K) →ₗ[F] K := LinearMap.proj o
  change φ (Finsupp.linearCombination F (fun a t => table (M t) (x t) a) c) = 0 at h
  rw [φ.map_finsupp_linearCombination] at h
  change Finsupp.linearCombination F (table (M o) (x o)) c = 0 at h
  have hc : c = 0 := hi (h.trans (map_zero (Finsupp.linearCombination F (table (M o) (x o)))).symm)
  rw [hc, map_zero]

/-- Three coordinates per compact factor, and every affine entry. -/
abbrev Label (I A : Type) := I ⊕ I ⊕ I ⊕ A

/-- Read the two leading row entries and one lower entry in each matrix. -/
def retained (M : I → Mat K) (x : A → K) : Label I A → K :=
  Sum.elim (fun i => (M i).1.1)
    (Sum.elim (fun i => (M i).2.1) (Sum.elim (fun i => (M i).1.2) x))

/-- A polynomial in the retained coordinates is in the span of the
symmetric-power entries on every fixed-determinant family. -/
theorem in_span [CharZero F] (M : T → I → Mat K) (x : T → A → K)
    (δ : I → F) (hd : ∀ t i, det (M t i) = algebraMap F K (δ i))
    (p : MvPolynomial (Label I A) F) :
    (fun t => aeval (retained (M t) (x t)) p) ∈ entries F M x := by
  let y := fun i t => retained (M t) (x t) i
  have h : Algebra.adjoin F (Set.range y) ≤ multipliers (entries F M x) := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    rcases i with i | i | i | j
    · exact (compact_three M x i (δ i) (fun t => hd t i)).1
    · exact (compact_three M x i (δ i) (fun t => hd t i)).2.1
    · exact (compact_three M x i (δ i) (fun t => hd t i)).2.2
    · exact affine_multiplier M x j
  have hy : aeval y p ∈ multipliers (entries F M x) := by
    apply h
    rw [← aeval_range]
    exact ⟨p,rfl⟩
  have hw := hy 1 (unit_entry M x)
  rw [mul_one] at hw
  convert hw using 1
  funext t
  exact (comp_aeval_apply y (Pi.evalAlgHom F (fun _ : T => K) t) p).symm

/-- An identity valid on a single fibre propagates to every realization
with the same determinants. -/
theorem move [CharZero F] (M : T → I → Mat K) (x : T → A → K)
    (δ : I → F) (hd : ∀ t i, det (M t i) = algebraMap F K (δ i)) (o : T)
    (hi : LinearIndependent F (table (M o) (x o))) (p : MvPolynomial (Label I A) F)
    (h : aeval (retained (M o) (x o)) p = 0) (t : T) :
    aeval (retained (M t) (x t)) p = 0 :=
  congrFun (vanishing o hi (in_span M x δ hd p) h) t

end OddZeta.V3.Period

#lint+ docBlameThm
