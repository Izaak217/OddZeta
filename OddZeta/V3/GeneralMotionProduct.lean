module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionArrows

/-! # Adjoining a fresh endpoint and passing to subproducts · v3.0.0

Apply an arithmetic sign change to a putative product relation.
The new column is detected by the doubled Abel class. Then the old
column is detected at the old marked point. Extension by zero on
unselected factors gives the converse passage to subproducts.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

namespace Selection


variable {A B C : Variety}

/-- The two column restrictions of each endomorphism of a product. -/
structure Product (A B C : Variety) where
  /-- Morphisms from the preceding product into the enlarged product. -/
  left : Arrows A C
  /-- Morphisms from the new factor into the enlarged product. -/
  right : Arrows B C
  /-- Restriction to the old factors. -/
  fst : C.E → left.F
  /-- Restriction to the new factor. -/
  snd : C.E → right.F
  /-- The restrictions determine the endomorphism. -/
  separate : ∀ e, fst e = 0 → snd e = 0 → e = 0
  /-- The pair of geometric points viewed in the product. -/
  join : A.V → B.V → C.V
  /-- Evaluation in column coordinates. -/
  eval : ∀ e v w, C.act e (join v w) = left.act (fst e) v + right.act (snd e) w

namespace Product

variable (P : Product A B C)

/-- Eliminate the last column by changing the sign of its endpoint alone. -/
theorem extend {v : A.V} {w w' : B.V} (hv : A.Free v) (hw : B.Free (w-w'))
    (s : C.V →+ C.V) (hold : ∀ f, s (P.left.act f v) = P.left.act f v)
    (hnew : ∀ f, s (P.right.act f w) = P.right.act f w') :
    C.Free (P.join v w) := by
  apply (C.free_iff _).mpr
  intro e he
  rw [P.eval] at he
  have hs := congrArg s he
  rw [map_add,hold,hnew,map_zero] at hs
  have hn : P.snd e = 0 := by
    apply P.right.detect hw
    rw [map_sub,sub_eq_zero]
    exact add_left_cancel (he.trans hs.symm)
  rw [hn,map_zero,LinearMap.zero_apply,add_zero] at he
  exact P.separate e (P.left.detect hv he) hn

end Product

/-- Coordinate projection and extension by zero in a subproduct.
The retraction is at the morphism level as well as on point spaces. -/
structure Subproduct (A C : Variety) where
  /-- Discard the unselected coordinates. -/
  project : C.V → A.V
  /-- Include the selected coordinates with zero elsewhere. -/
  embed : A.V →+ C.V
  /-- Extend an endomorphism by zero on the remaining factors. -/
  lift : A.E → C.E
  /-- Restrict to the chosen summand. -/
  block : C.E →+ A.E
  /-- Restricting the lifted endomorphism restores the original. -/
  split : ∀ e, block (lift e) = e
  /-- Evaluation of the lifted endomorphism on arbitrary points. -/
  eval : ∀ e v, C.act (lift e) v = embed (A.act e (project v))

/-- Every sublist of a list satisfying the geometric point criterion also satisfies it. -/
theorem Subproduct.free (S : Subproduct A C) {v : C.V} (hv : C.Free v) :
    A.Free (S.project v) := by
  apply (A.free_iff _).mpr
  intro e he
  have h := (C.free_iff _).mp hv (S.lift e) (by rw [S.eval,he,map_zero])
  rw [← S.split e,h,map_zero]

end Selection
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
