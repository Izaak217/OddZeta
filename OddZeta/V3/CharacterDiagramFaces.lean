module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterFaceComplex
public import Mathlib.Algebra.Group.Hom.Defs

/-! # The ordered face complex with varying coefficient groups · v3.0.0

Each intersection of labelled components has its own group. To
evaluate the differential on one intersection we first restrict all
terms to that intersection. Only restrictions along inclusions are
used. With this convention every nested restriction is compared inside
one group, so both cancellation and naturality follow without an
identification of the coefficient groups at different faces.
-/

@[expose] public section

namespace OddZeta.V3.Character.Cube.Suspension.Faces

variable {I J V W : Type} [AddCommGroup V] [AddCommGroup W]

/-- Every term of the differential on a list uses a sublist of its labels. -/
theorem congr_subset {l : List I} {f g : List I → V}
    (h : ∀ s, s ⊆ l → f s = g s) : diff f l = diff g l := by
  induction l generalizing f g with
  | nil => rw [diff, diff]
  | cons i l ih =>
    rw [cons, cons, h l (List.subset_cons_of_subset _ (List.Subset.refl _))]
    congr 1
    exact ih (fun s hs => h _ (List.cons_subset_cons _ hs))

/-- A group homomorphism commutes with the alternating sum. -/
theorem diff_map (r : V →+ W) (f : List I → V) (s : List I) :
    r (diff f s) = diff (fun t => r (f t)) s := by
  induction s generalizing f with
  | nil => rw [diff, diff, map_zero]
  | cons i s ih => rw [cons, map_sub, cons, ih]

/-- Coefficient groups of the face intersections and their restriction maps.
The values of restriction outside nested label sets are immaterial and
may be chosen to be zero. -/
structure Diagram (I : Type) where
  /-- The coefficient group on each intersection. -/
  V : List I → Type
  /-- Its additive group structure. -/
  [add : ∀ s, AddCommGroup (V s)]
  /-- Restriction from the face indexed by s to the one indexed by t. -/
  res : ∀ s t, V s →+ V t
  /-- Nested restrictions compose. -/
  comp : ∀ {s t u : List I}, s ⊆ t → t ⊆ u → ∀ x, res t u (res s t x) = res s u x

attribute [instance] Diagram.add

namespace Diagram

variable (A : Diagram I)

/-- A family of cochains in the intersection groups. -/
abbrev Cochain := ∀ s, A.V s

/-- Restrict to a fixed intersection. -/
def atFace (f : A.Cochain) (s : List I) (t : List I) := A.res t s (f t)

/-- The alternating face differential. -/
def d (f : A.Cochain) : A.Cochain := fun s => diff (A.atFace f s) s

/-- Restricting a differential through an intermediate intersection
does not change the result. -/
theorem restriction (f : A.Cochain) {s t : List I} (h : t ⊆ s) :
    A.atFace (A.d f) s t = diff (A.atFace f s) t := by
  rw [atFace, d, diff_map]
  exact congr_subset (fun _ hi => A.comp hi h _)

/-- The square of the face differential vanishes for arbitrary commuting
restriction maps on nested intersections. -/
theorem square (f : A.Cochain) (s : List I) : A.d (A.d f) s = 0 := by
  rw [d]
  exact (congr_subset (g := diff (A.atFace f s)) (fun _ h => A.restriction f h)).trans
    (Faces.square _ _)

/-- Normalization with possibly different groups on different intersections. -/
def Normal (f : A.Cochain) : Prop := ∀ l i r, f (l ++ i::i::r) = 0

/-- Restriction to a fixed intersection preserves normalization. -/
theorem normal_at {f : A.Cochain} (hf : A.Normal f) (s : List I) :
    Faces.Normal (A.atFace f s) := by
  intro l i r
  rw [atFace, hf, map_zero]

/-- The differential preserves normalization for varying coefficient groups. -/
theorem closed {f : A.Cochain} (hf : A.Normal f) : A.Normal (A.d f) := by
  intro l i r
  exact (A.normal_at hf _).closed l i r

/-- A pullback of diagrams covering a map of labels. -/
structure Map (B : Diagram J) (g : I → J) where
  /-- The morphism on a single intersection. -/
  pull : ∀ s, B.V (s.map g) →+ A.V s
  /-- Compatibility with the restrictions to smaller intersections. -/
  natural : ∀ {s t : List I}, s ⊆ t → ∀ x,
    pull t (B.res (s.map g) (t.map g) x) = A.res s t (pull s x)

namespace Map

variable {A} {B : Diagram J} {g : I → J} (P : A.Map B g)

/-- Pullback of a family of cochains, with all changes of coefficient group. -/
def cochain (f : B.Cochain) : A.Cochain := fun s => P.pull s (f (s.map g))

/-- Pullback on the full face complex is a cochain map. -/
theorem commute (f : B.Cochain) (s : List I) : A.d (P.cochain f) s = P.cochain (B.d f) s := by
  change diff (A.atFace (P.cochain f) s) s =
    P.pull s (diff (B.atFace f (s.map g)) (s.map g))
  rw [diff_map]
  refine Eq.trans ?_ (Faces.natural g (fun t => P.pull s (B.atFace f (s.map g) t)) s)
  exact congr_subset (fun _ h => (P.natural h _).symm)

/-- A degenerate image of labels gives a zero component. -/
theorem degenerate {f : B.Cochain} (hf : B.Normal f) {s : List I}
    {l r : List J} {j : J} (h : s.map g = l ++ j::j::r) : P.cochain f s = 0 := by
  have he : f (s.map g) = 0 := by rw [h]; exact hf l j r
  rw [cochain, he, map_zero]

/-- Pullback preserves the normalized subcomplex. -/
theorem normal {f : B.Cochain} (hf : B.Normal f) : A.Normal (P.cochain f) := by
  intro l i r
  apply P.degenerate hf (l := l.map g) (r := r.map g) (j := g i)
  simp

/-- The two adjacent faces over a single label cancel on the full
diagram, including their individual restriction maps. -/
theorem cancellation [DecidableEq I] {A B : Diagram (I × Bool)}
    (i : I) (Q : A.Map B (collapse i)) {f : B.Cochain} (hf : B.Normal f)
    (l r : List (I × Bool)) :
    Q.cochain f (l ++ (i,false)::(i,true)::r) = 0 ∧
    A.d (Q.cochain f) (l ++ (i,false)::(i,true)::r) = 0 := by
  have h : (l ++ (i,false)::(i,true)::r).map (collapse i) =
      l.map (collapse i) ++ (i,true)::(i,true)::r.map (collapse i) := by
    simp [collapse]
  rw [Q.commute]
  exact ⟨Q.degenerate hf h, Q.degenerate (B.closed hf) h⟩

end Map

end Diagram

end OddZeta.V3.Character.Cube.Suspension.Faces

#lint+ docBlameThm
