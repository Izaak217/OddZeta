module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterGerms

/-! # The Leray argument from stalks to the abutment · v3.0.0

The direct image sheaf in a fixed degree supplies an endomorphism
ring and its faithful family of stalk maps. Sheaf cohomology gives a
ring map on endomorphisms. A graded piece of the finite filtration of
the abutment is an equivariant subquotient of the second page. These
ordinary ingredients do not refer to the projector or its vanishing.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube.Suspension

variable {I K R : Type} [Field K] [Ring R]

/-- Ordered product in the ring of sheaf endomorphisms. -/
def product (r : I → R) : List I → R
  | [] => 1
  | i::l => (1 - r i) * product r l

/-- Any ordinary action of the endomorphism ring respects selection. -/
theorem product_eq {A : ActionSpace I K} (r : I → R) (f : R →+* Module.End K A.V)
    (hf : ∀ i, f (r i) = A.op.op i) (l : List I) : f (product r l) = A.op.select l := by
  induction l with
  | nil => rw [product, map_one]; rfl
  | cons i l ih =>
    rw [product, map_mul, map_sub, map_one, hf, ih]
    rfl

variable {z : ℂ} {n : ℕ} {G : ConeGroups z n K} {q : ℤ}

/-- Ordinary actions on the sheaf of a fixed direct image degree and on
one cohomology group of that sheaf. -/
structure SheafAction (D : ∀ t : Base z n, Germs G t q) (B : ActionSpace (Label n) K) where
  /-- Endomorphism ring of the cohomology sheaf. -/
  E : Type
  /-- Ring operations are addition and composition. -/
  [ring : Ring E]
  /-- Sheaf pullbacks of resets. -/
  reset : Label n → E
  /-- Each stalk functor gives a ring homomorphism. -/
  stalk : ∀ t, E →+* Module.End K (D t).stalk.V
  /-- Sheaf morphisms are determined on all stalks. -/
  faithful : ∀ a, (∀ t, stalk t a = 0) → a = 0
  /-- Reset maps on germs. -/
  localMap : ∀ t i, stalk t (reset i) = (D t).stalk.op.op i
  /-- Action on the cohomology of the sheaf. -/
  globalMap : E →+* Module.End K B.V
  /-- Reset maps on this cohomology group. -/
  onPage : ∀ i, globalMap (reset i) = B.op.op i

attribute [instance] SheafAction.ring

/-- Vanishing passes to the second page by taking germs, using their
faithfulness, and applying the cohomology functor. -/
theorem SheafAction.vanish {D : ∀ t : Base z n, Germs G t q} {B : ActionSpace (Label n) K}
    (U : SheafAction D B) (l : List (Label n)) (h : LocalZero G l) :
    B.op.select l = 0 := by
  have he : product U.reset l = 0 :=
    U.faithful _ fun t => (product_eq U.reset (U.stalk t) (U.localMap t) l).trans
      ((D t).vanish l h)
  rw [← product_eq U.reset U.globalMap U.onPage, he, map_zero]

variable {A B : ActionSpace I K}

/-- The relation identifies a cycle on a page with a representative in
a layer of the abutment, modulo the preceding layer. Only the indicated
consequences of an equivariant subquotient are needed. -/
structure Layer (F : Steps A) (i : ℕ) (B : ActionSpace I K) where
  /-- Cycles inside the page. -/
  Z : ActionSpace I K
  /-- Inclusion into the page. -/
  inc : Arrow Z B
  /-- Injectivity of inclusion. -/
  inj : Function.Injective inc.map
  /-- Representatives of the image of each cycle in the filtration. -/
  graph : Z.V → A.V → Prop
  /-- A representative at the next step comes from a cycle. -/
  onto : ∀ x ∈ F.layer (i+1), ∃ y, graph y x
  /-- Representatives of zero belong to the previous step. -/
  zero : ∀ x, graph 0 x → x ∈ F.layer i
  /-- The quotient map is additive. -/
  sub : ∀ y x y' x', graph y x → graph y' x' → graph (y-y') (x-x')
  /-- The quotient map is equivariant for all resets. -/
  natural : ∀ j y x, graph y x → graph (Z.op.op j y) (A.op.op j x)

namespace Layer

variable {F : Steps A} {i : ℕ} (D : Layer F i B)

/-- Apply a product of complementary resets to representatives. -/
theorem selection (l : List I) (y : D.Z.V) (x : A.V) (h : D.graph y x) :
    D.graph (D.Z.op.select l y) (A.op.select l x) := by
  induction l with
  | nil => exact h
  | cons j l ih => exact D.sub _ _ _ _ ih (D.natural j _ _ ih)

include D in
/-- Vanishing on a page implies strict lowering on the corresponding
layer of the abutment. -/
theorem lower (l : List I) (h : B.op.select l = 0) (x : A.V) (hx : x ∈ F.layer (i+1)) :
    A.op.select l x ∈ F.layer i := by
  obtain ⟨y,hy⟩ := D.onto x hx
  have he : D.Z.op.select l y = 0 := by
    apply D.inj
    rw [D.Z.op.natural B.op l D.inc.map D.inc.commute, h, LinearMap.zero_apply, map_zero]
  apply D.zero
  exact he ▸ D.selection l y x hy

end Layer

/-- Ordinary data of a convergent finite Leray filtration in a fixed
total degree on one comparison cone. -/
structure Abutment (G : ConeGroups z n K) (A : ActionSpace (Label n) K) where
  /-- Stalks in all local degrees. -/
  germs : ∀ q t, Germs G t q
  /-- Filtration in the specified degree. -/
  steps : Steps A
  /-- Direct image degree contributing to each layer. -/
  degree : ℕ → ℤ
  /-- Corresponding term on the second page. -/
  term : ℕ → ActionSpace (Label n) K
  /-- Stalk and cohomology actions of the same sheaf endomorphism ring. -/
  sheaf : ∀ i, SheafAction (germs (degree i)) (term i)
  /-- The graded piece is a natural subquotient of this term. -/
  graded : ∀ i, Layer steps i (term i)

/-- Construct the Leray lowering property from sheaf and filtration data. -/
def Abutment.leray {A : ActionSpace (Label n) K} (D : Abutment G A) : Leray G A where
  steps := D.steps
  natural l h i := (D.graded i).lower l ((D.sheaf i).vanish l h)

/-- A global cohomology sequence with the ordinary two Leray filtrations. -/
structure DirectImage {A B : ActionSpace (Label n) K}
    (f : Arrow A B) (G : ConeGroups z n K) where
  /-- Exact sequence of the cone. -/
  seq : Sequence f
  /-- Adjacent earlier degree. -/
  before : Abutment G seq.previous
  /-- Adjacent later degree. -/
  after : Abutment G seq.next

/-- Pass to the global comparison using ordinary direct images on open sets. -/
def DirectImage.comparison {A B : ActionSpace (Label n) K}
    {f : Arrow A B} (D : DirectImage f G) : Global f G where
  seq := D.seq
  before := D.before.leray
  after := D.after.leray

/-- The ordinary cohomological data of the suspension before applying
the selector. The final top factor uses the ordered Tate generators. -/
structure Ordinary (z : ℂ) (n : ℕ) (K E : Type) [Field K] [AddCommGroup E] [Module K E] where
  /-- Local cohomology at every patch. -/
  neighborhoods : Neighborhoods z n K
  /-- Relative cohomology of the suspension. -/
  rel : ActionSpace (Label n) K
  /-- Absolute cohomology of the smooth suspension. -/
  abs : ActionSpace (Label n) K
  /-- Relative cohomology of its open part. -/
  tor : ActionSpace (Label n) K
  /-- Forget the relative condition. -/
  forget : Arrow rel abs
  /-- Restriction to the open part. -/
  restrict : Arrow rel tor
  /-- Descent for the first comparison sequence. -/
  left : DirectImage forget (forgetGroups neighborhoods)
  /-- Descent for the second comparison sequence. -/
  right : DirectImage restrict (restrictGroups neighborhoods)
  /-- Künneth terms in the indicated total degree. -/
  pieces : Pieces (Label n) K
  /-- Equivariant decomposition under the torus chart. -/
  decompose : Arrow tor pieces.action
  /-- Künneth isomorphism before applying the projector. -/
  kunneth : Function.Bijective decompose.map
  /-- Base cohomology tensored with the top exterior power of the torus. -/
  mark : pieces.V Finset.univ ≃ₗ[K] E

/-- Construct the ordinary presentation without any hypothesis on the
behavior of a projector or on a comparison with closed fibers. -/
def Ordinary.presentation {E : Type} [AddCommGroup E] [Module K E]
    (T : Ordinary z n K E) : Presentation z n K E where
  neighborhoods := T.neighborhoods
  rel := T.rel
  abs := T.abs
  tor := T.tor
  forget := T.forget
  restrict := T.restrict
  left := T.left.comparison
  right := T.right.comparison
  pieces := T.pieces
  decompose := T.decompose
  kunneth := T.kunneth
  mark := T.mark

end OddZeta.V3.Character.Cube.Suspension

#lint+ docBlameThm
