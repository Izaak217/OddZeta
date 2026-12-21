module

import Batteries.Tactic.Lint
public import OddZeta.V3.DepthRows



/-! # Simultaneous variation over all sorted paths and the regularized zeta path · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Binary


variable {K V W U : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
    {I O T : Type} {S : Set (Module.Dual K V)}

namespace Paths

variable {P : Paths K V W U I O T} {N n : ℕ} {L : Truncation P.F P.Z N}

/-- A finite list in increasing length and, within one point and
length, lexicographic order. No rank conclusion is included. -/
structure Selection (L : Truncation P.F P.Z N) (v : Fin n → V) where
  /-- Marked endpoint. -/
  atPoint : Fin n → I
  /-- A Lyndon factorization tree for each word. -/
  tree : Fin n → Tree
  /-- The Lyndon cut order at every internal node. -/
  cuts : ∀ j, (tree j).ordered
  /-- There is at least one inversion in every chosen word. -/
  nonsorted : ∀ j, ¬Sorted (tree j).read
  /-- Word lengths lie within the system. -/
  bound : ∀ j, (tree j).read.length ≤ N
  /-- Only words at a common point must be ordered. -/
  order : ∀ j k, k < j → atPoint k = atPoint j →
    (tree k).read.length < (tree j).read.length ∨ Before (tree k).read (tree j).read
  /-- Comparison diagonal. -/
  coeff : Fin n → K
  /-- No vanishing graded entry. -/
  coeff_ne : ∀ j, coeff j ≠ 0
  /-- Lower terms are allowed at the same marked point. -/
  triangular : ∀ j, Presented L (atPoint j) (tree j).read (v j) (coeff j)

variable [Fintype I] [CharZero K] {v : Fin n → V}

/-- At finite height all selected entries vary freely while arbitrarily
many old sorted and zeta coordinates remain unchanged. -/
theorem Selection.reach (A : Selection L v) (hs : ∀ u, P.move u ∈ TensorRow.stable S)
    (hw : P.Separated) (ht : Spanning L) {f : Module.Dual K V} (hf : f ∈ S)
    (h0 : ∀ i, f (P.target i (L.col [])) = 1) (b : Fin n → K) :
    ∃ g ∈ TensorRow.envelope S, (∀ i, g (v i) = b i) ∧
      ∀ x ∈ P.fixedSpace, g x = f x := by
  choose D h using fun j => P.locate hs hw (A.atPoint j) (A.tree j) (A.nonsorted j)
  have hp (j : Fin n) : D j (v j) = A.coeff j • P.target (A.atPoint j) (L.col []) :=
    (h j).pivot L (A.cuts j) (A.bound j) (A.triangular j)
  let B : TensorRow.Steps S v := {
    jump := D
    mem := fun j => (h j).mem
    nil := fun j => ⟨N, (h j).nil L (A.cuts j) ht⟩
    lower := fun j k hkj =>
      (h j).earlier L (A.cuts j) (A.bound j) (A.triangular k) (A.order j k hkj)
    diag := by
      intro j k
      rw [hp, map_smul, (h j).unit L (A.cuts j), smul_zero] }
  have hne (j : Fin n) : f (B.jump j (v j)) ≠ 0 := by
    change f (D j (v j)) ≠ 0
    rw [hp, map_smul, smul_eq_mul, h0, mul_one]
    exact A.coeff_ne j
  obtain ⟨g,hg,he,hb⟩ := B.prescribe (TensorRow.subset_envelope S hf) hne b
  exact ⟨g,hg,he,fun x hx => hb x (fun j => (h j).fixed hx)⟩

end Paths

end OddZeta.V3.Binary

#lint+ docBlameThm
