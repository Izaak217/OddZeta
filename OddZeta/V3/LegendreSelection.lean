module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependence
public import OddZeta.V3.LegendreTable
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreSelection · v3.0.0

Selecting bases of actual marked displacements in a mixed collection
of real Legendre curves.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


open Forms Forms.Abel

variable {I A : Type} {J : I → Type}

/-- The first two kinds only, in the ordinary period labelling order. -/
abbrev Ordinary (J : I → Type) := Period.Label I ((Σ i, J i) ⊕ (Σ i, J i))

namespace Samples

variable (D : Samples J)

/-- Restriction to a subfamily of endpoints, retaining all curves. -/
def restrict (S : ∀ i, Set (J i)) : Samples (fun i => S i) where
  m := D.m
  t i j := D.t i j
  hm := D.hm
  ht i j := D.ht i j
  algm := D.algm
  algt i j := D.algt i j

/-- A labelled basis among the original points, separately for each
curve. This includes the case of an empty basis on torsion lists. -/
structure Selection (D : Samples J) where
  /-- Original labels used by the basis. -/
  S : ∀ i, Set (J i)
  /-- Linear independence in the actual rationalized point group. -/
  independent : ∀ i, LinearIndependent ℚ
    (fun j : S i => rationalPoint (D.hm i) (D.t i j))
  /-- Every point lies in the selected rational span. -/
  spans : ∀ i j, rationalPoint (D.hm i) (D.t i j) ∈ Submodule.span ℚ
    (Set.range (fun k : S i => rationalPoint (D.hm i) (D.t i k)))
  /-- Cardinality counted by the actual rank. -/
  size : ∀ i, Nat.card (S i) = pointRank (D.hm i) (D.t i)

/-- Every finite collection of lists admits such an indexed basis. -/
def select [∀ i, Finite (J i)] : D.Selection :=
  let h := fun i => basis_subset (D.hm i) (D.t i)
  ⟨fun i => (h i).choose, fun i => (h i).choose_spec.1,
    fun i => (h i).choose_spec.2.1, fun i => (h i).choose_spec.2.2⟩

/-- K,E,K′ and both ordinary coordinates F,G of every given path. -/
def ordinary : Ordinary J → ℂ :=
  Sum.elim (fun i => (K (D.m i):ℂ)) (Sum.elim (fun i => (E (D.m i):ℂ))
    (Sum.elim (fun i => (K (1-D.m i):ℂ)) (Sum.elim
      (fun j => (F (D.m j.1) (D.t j.1 j.2):ℂ)) (fun j => (G (D.m j.1) (D.t j.1 j.2):ℂ)))))

/-- Ordinary coordinates together with a common initial family g. -/
def core (g : A → ℂ) : Ordinary J ⊕ A → ℂ := Sum.elim D.ordinary g

/-- Include also all complementary E′ readings. -/
def complete (g : A → ℂ) : (Ordinary J ⊕ A) ⊕ I → ℂ :=
  Sum.elim (D.core g) (fun i => (E (1-D.m i):ℂ))

variable {L : IntermediateField ℚ ℂ}

/-- Exactly the omitted F and G coordinates are recovered from a basis
by the abelian group law and the second-kind algebraic correction. -/
theorem Selection.mem {D : Samples J} (s : D.Selection)
    (hL : algebraicClosure ℚ ℂ ≤ L)
    (h : ∀ a, (D.restrict s.S).ordinary a ∈ L) (i : I) (j : J i) :
    (F (D.m i) (D.t i j):ℂ) ∈ L ∧ (G (D.m i) (D.t i j):ℂ) ∈ L := by
  refine dependent_mem (D.hm i) (D.algm i) hL (h (.inl i)) (h (.inr (.inl i)))
    (v := fun k : s.S i => D.t i k) (fun k => D.ht i k) (fun k => D.algt i k) ?_
    (D.ht i j) (D.algt i j) (s.spans i j)
  intro k
  exact ⟨h (.inr (.inr (.inr (.inl ⟨i,k⟩)))),h (.inr (.inr (.inr (.inr ⟨i,k⟩))))⟩

end Samples


end OddZeta.V3.Legendre

#lint+ docBlameThm
