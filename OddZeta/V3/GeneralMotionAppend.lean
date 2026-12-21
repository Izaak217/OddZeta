module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionProduct
public import OddZeta.V3.GeneralMotionEndpoints
public import OddZeta.V3.GeneralMotionOrdinate

/-! # One extension of the endomorphism point criterion · v3.0.0

The finite ground field for this step contains the old point and
the geometric morphisms of both columns. Its automorphisms act on
the new marked points through their actual coordinates. The prime
and the sign automorphism are then chosen inside the proof.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

namespace Selection


open Beta.Ends (Numbers)

variable {A B C : Variety} {q : ℕ}

/-- Markings over the current finite field of definition.
The field is allowed to depend on the preceding finite list. -/
structure Ground (P : Product A B C) (S : Endpoints B q) (v : A.V) where
  /-- The current field of definition. -/
  K : Type
  /-- Its field operations. -/
  [field : Field K]
  /-- This extension of the rationals is finite. -/
  [finite : NumberField K]
  /-- Its chosen inclusion in the geometric field. -/
  [algebra : Algebra K Numbers]
  /-- The action on old point classes. -/
  old : (Numbers ≃ₐ[K] Numbers) → A.V →+ A.V
  /-- The action on point classes of the new factor. -/
  fresh : (Numbers ≃ₐ[K] Numbers) → B.V →+ B.V
  /-- The action on the enlarged product. -/
  total : (Numbers ≃ₐ[K] Numbers) → C.V →+ C.V
  /-- The old point is defined over the finite field. -/
  fixed : ∀ σ, old σ v = v
  /-- The morphisms in the old column are defined over that field. -/
  left : ∀ σ f u, total σ (P.left.act f u) = P.left.act f (old σ u)
  /-- Likewise for the morphisms in the new column. -/
  right : ∀ σ f u, total σ (P.right.act f u) = P.right.act f (fresh σ u)
  /-- The geometric Abel class assigned to affine coordinates, extended by zero off the curve. -/
  affine : Numbers → Numbers → B.V
  /-- Geometric functoriality in affine coordinates. -/
  equiv : ∀ σ x y, fresh σ (affine x y) = affine (σ x) (σ y)
  /-- Actual marked Abel class on the positive branch. -/
  positive : ∀ l hl, S.marked l hl =
    affine (l : Numbers)⁻¹ (ordinate (by have h := S.level; omega : 0 < q) hl)
  /-- Its image under the involution on the model. -/
  negative : ∀ l hl, S.companion l hl =
    affine (l : Numbers)⁻¹ (-ordinate (by have h := S.level; omega : 0 < q) hl)

attribute [instance] Ground.field Ground.finite Ground.algebra

namespace Ground

variable {P : Product A B C} {S : Endpoints B q} {v : A.V} (G : Ground P S v)

/-- The sign change on the actual ordinate induces the marked involution. -/
theorem change {l : ℕ} (hl : 1 < l) (hq : 0 < q)
    (σ : Numbers ≃ₐ[G.K] Numbers) (hs : σ (ordinate hq hl) = -ordinate hq hl) :
    G.fresh σ (S.marked l hl) = S.companion l hl := by
  rw [G.positive,G.negative,G.equiv,map_inv₀,map_natCast,hs]

include G in
/-- One can adjoin a point with arbitrarily large prime denominator
while preserving the endomorphism point criterion over the full product. -/
theorem append (hv : A.Free v) (N : ℕ) :
    ∃ l > N, ∃ hl : l.Prime, C.Free (P.join v (S.marked l hl.one_lt)) := by
  have hq : 0 < q := by have h := S.level; omega
  obtain ⟨M,hM⟩ := S.high
  obtain ⟨l,hl,hp,σ,hs⟩ := prime_flip G.K hq (N+M)
  refine ⟨l,by omega,hp,P.extend hv (hM l (by omega) hp.one_lt) (G.total σ) ?_ ?_⟩
  · intro f
    rw [G.left,G.fixed]
  · intro f
    rw [G.right,G.change hp.one_lt hq σ hs]

end Ground

end Selection
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
