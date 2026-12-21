module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterIntersection

/-! # Relative cones of ordered face comparisons · v3.0.0

The relative complex uses the source and the shifted target with
differential (dx, fx - dy). All signs and normalized subcomplex
conditions are checked for varying coefficient groups. A commuting
square of ordinary face maps induces the corresponding morphism on
relative cones.
-/

@[expose] public section

namespace OddZeta.V3.Character.Cube.Suspension.Faces

namespace Diagram

variable {I J L M : Type} {A : Diagram I} {B : Diagram J} {g : I → J}

/-- Subtraction commutes with the face differential. -/
theorem d_sub (x y : A.Cochain) : A.d (x-y) = A.d x - A.d y := by
  funext s
  change diff (A.atFace (x-y) s) s = diff (A.atFace x s) s - diff (A.atFace y s) s
  rw [← Faces.sub]
  exact congr_subset fun _ _ => map_sub _ _ _

/-- Normalized cochains are closed under subtraction. -/
theorem normal_sub {x y : A.Cochain} (hx : A.Normal x) (hy : A.Normal y) : A.Normal (x-y) := by
  intro l i r
  rw [Pi.sub_apply, hx, hy, sub_zero]

namespace Map

variable (P : A.Map B g)

/-- The differential on the relative cone in cohomological convention. -/
def relative (x : B.Cochain × A.Cochain) : B.Cochain × A.Cochain :=
  (B.d x.1, P.cochain x.1 - A.d x.2)

/-- The two mixed terms cancel with precisely these signs. -/
theorem relative_square (x : B.Cochain × A.Cochain) :
    P.relative (P.relative x) = 0 := by
  refine Prod.ext (funext (B.square _)) ?_
  change P.cochain (B.d x.1) - A.d (P.cochain x.1 - A.d x.2) = 0
  have hz : A.d (A.d x.2) = 0 := funext (A.square x.2)
  rw [d_sub, hz, sub_zero, funext (P.commute x.1), sub_self]

/-- The normalized relative face complex is preserved. -/
theorem relative_normal {x : B.Cochain × A.Cochain} (hx : B.Normal x.1)
    (hy : A.Normal x.2) : B.Normal (P.relative x).1 ∧ A.Normal (P.relative x).2 :=
  ⟨B.closed hx, normal_sub (P.normal hx) (A.closed hy)⟩

/-- Every arrow of the diagram is additive. -/
theorem cochain_sub (x y : B.Cochain) : P.cochain (x-y) = P.cochain x - P.cochain y :=
  funext fun _ => map_sub _ _ _

variable {C : Diagram L} {D : Diagram M} {j : M → J} {h : L → I} {k : L → M}
  (Q : C.Map A h) (R : D.Map B j) (T : C.Map D k)

/-- Induced morphism on source and shifted target. -/
def relativeMap (x : B.Cochain × A.Cochain) : D.Cochain × C.Cochain :=
  (R.cochain x.1, Q.cochain x.2)

/-- A commuting square of face diagrams gives a cochain map on the two
relative cones, including coefficients on intersections. -/
theorem relative_commute
    (hs : ∀ x, Q.cochain (P.cochain x) = T.cochain (R.cochain x))
    (x : B.Cochain × A.Cochain) :
    T.relative (Q.relativeMap R x) = Q.relativeMap R (P.relative x) := by
  refine Prod.ext (funext (R.commute _)) ?_
  change T.cochain (R.cochain x.1) - C.d (Q.cochain x.2) =
    Q.cochain (P.cochain x.1 - A.d x.2)
  rw [Q.cochain_sub, hs, funext (Q.commute x.2)]

/-- On the cone the two comparison arrows respect both normalization
conditions even when the label maps collapse two components. -/
theorem relativeMap_normal {x : B.Cochain × A.Cochain} (hx : B.Normal x.1)
    (hy : A.Normal x.2) :
    D.Normal (Q.relativeMap R x).1 ∧ C.Normal (Q.relativeMap R x).2 :=
  ⟨R.normal hx, Q.normal hy⟩

end Map

end Diagram

end OddZeta.V3.Character.Cube.Suspension.Faces

#lint+ docBlameThm
