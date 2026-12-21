module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterSelector

/-! # Mapping cones and finite descent for selected summands · v3.0.0

The locality principle needed for the two arrows of the suspension is
used on the graded pieces of a finite filtration of their mapping cones.
An idempotent which strictly lowers such a filtration is zero.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube.Suspension

/-- One vector space with labelled resets. -/
structure ActionSpace (I K : Type) [Field K] where
  /-- Cohomology in the indicated degree. -/
  V : Type
  /-- Its additive group. -/
  [addV : AddCommGroup V]
  /-- Its coefficient structure. -/
  [modV : Module K V]
  /-- Natural pullbacks of the resets. -/
  op : Resets I K V

attribute [instance] ActionSpace.addV ActionSpace.modV

/-- Morphisms commuting with each of the pullbacks. -/
structure Arrow {I K : Type} [Field K] (A B : ActionSpace I K) where
  /-- Underlying cohomology map. -/
  map : A.V →ₗ[K] B.V
  /-- Equivariance before selection. -/
  commute : ∀ i x, map (A.op.op i x) = B.op.op i (map x)

variable {I K : Type} [Field K] {A B C D : ActionSpace I K}

/-- The map induced on the selected spaces. -/
def Arrow.star (f : Arrow A B) (l : List I) :=
  A.op.restrict B.op l f.map f.commute

/-- An equivariant bijection restricts to an isomorphism of the images. -/
theorem Arrow.restrict_bijective (f : Arrow A B) (l : List I) (hf : Function.Bijective f.map) :
    Function.Bijective (f.star l) := by
  constructor
  · exact fun _ _ he => Subtype.ext (hf.1 (congrArg Subtype.val he))
  · intro y
    obtain ⟨v,hv⟩ := y.property
    obtain ⟨u,hu⟩ := hf.2 v
    exact ⟨⟨A.op.select l u, ⟨u,rfl⟩⟩, Subtype.ext
      ((A.op.natural B.op l f.map f.commute u).trans ((congrArg (B.op.select l) hu).trans hv))⟩

/-- Between two zero selected spaces every arrow gives a bijection. -/
theorem Arrow.restrict_empty (f : Arrow A B) (l : List I)
    (ha : A.op.select l = 0) (hb : B.op.select l = 0) : Function.Bijective (f.star l) := by
  have hzero (U : ActionSpace I K) (hu : U.op.select l = 0) (x : (U.op.select l).range) :
      x = 0 := by
    obtain ⟨u,he⟩ := x.property
    exact Subtype.ext (he.symm.trans (DFunLike.congr_fun hu u))
  exact ⟨fun x y _ => (hzero A ha x).trans (hzero A ha y).symm,
    fun y => ⟨0,(map_zero _).trans (hzero B hb y).symm⟩⟩

/-- A five-term portion of the mapping-cone sequence. -/
structure Cone (f : Arrow A B) (g : Arrow C D) where
  /-- Cohomology of the cone. -/
  middle : ActionSpace I K
  /-- Ingoing morphism. -/
  left : Arrow B middle
  /-- Outgoing morphism. -/
  right : Arrow middle C
  /-- Successive maps compose to zero on the left. -/
  killLeft : ∀ x, left.map (f.map x) = 0
  /-- Exactness in the center. -/
  exact : ∀ x, right.map x = 0 → ∃ y, left.map y = x
  /-- Successive maps compose to zero on the right. -/
  killRight : ∀ x, g.map (right.map x) = 0

/-- Two adjacent comparisons give vanishing of selected cohomology on the cone. -/
theorem Cone.vanish {f : Arrow A B} {g : Arrow C D} (U : Cone f g) (l : List I)
    (hf : Function.Surjective (f.star l)) (hg : Function.Injective (g.star l)) :
    U.middle.op.select l = 0 := by
  apply LinearMap.ext
  intro x
  let p := U.middle.op.select l x
  have hp : U.middle.op.select l p = p := U.middle.op.idempotent l x
  have hz : U.right.map p = 0 := by
    have hm : U.right.map p ∈ (C.op.select l).range :=
      ⟨U.right.map x, (U.middle.op.natural C.op l U.right.map U.right.commute x).symm⟩
    let c : (C.op.select l).range := ⟨_,hm⟩
    have he : g.star l c = 0 := Subtype.ext (U.killRight p)
    exact congrArg Subtype.val (hg (he.trans (map_zero _).symm))
  obtain ⟨y, hy⟩ := U.exact p hz
  obtain ⟨a,ha⟩ := hf ⟨B.op.select l y, y, rfl⟩
  have he : f.map a.val = B.op.select l y := congrArg Subtype.val ha
  change p = 0
  rw [← hp, ← hy, ← B.op.natural U.middle.op l U.left.map U.left.commute, ← he, U.killLeft]

/-- Filtration of an abutment, with finite length in this total degree. -/
structure Steps (A : ActionSpace I K) where
  /-- Increasing filtration. -/
  layer : ℕ → Submodule K A.V
  /-- Exposed bottom layer. -/
  zero : layer 0 = ⊥
  /-- Finite exhaustion. -/
  top : ∃ n, layer n = ⊤

/-- An idempotent which vanishes on each associated graded piece is zero. -/
theorem Steps.lowering (F : Steps A) (l : List I)
    (h : ∀ i, ∀ x ∈ F.layer (i+1), A.op.select l x ∈ F.layer i) : A.op.select l = 0 := by
  have hz (n : ℕ) (x : A.V) (hx : x ∈ F.layer n) : A.op.select l x = 0 := by
    induction n generalizing x with
    | zero =>
      rw [F.zero, Submodule.mem_bot] at hx
      rw [hx, map_zero]
    | succ n ih => exact (A.op.idempotent l x).symm.trans (ih _ (h n x hx))
  obtain ⟨n, hn⟩ := F.top
  exact LinearMap.ext (fun x => hz n x (by rw [hn]; exact Submodule.mem_top))

/-- The three middle maps of a comparison sequence, with both cone terms. -/
structure Sequence (f : Arrow A B) where
  /-- Cohomology of the cone one degree earlier. -/
  previous : ActionSpace I K
  /-- Cohomology of the cone in the current degree. -/
  next : ActionSpace I K
  /-- Connecting map into the source. -/
  into : Arrow previous A
  /-- Map from the target to the cone. -/
  out : Arrow B next
  /-- Exactness at the source. -/
  left : ∀ x, f.map x = 0 → ∃ y, into.map y = x
  /-- Exactness at the target. -/
  right : ∀ y, out.map y = 0 → ∃ x, f.map x = y

/-- A comparison is invertible on the selected summands when its two
cone groups have filtrations lowered by the projector. -/
theorem Sequence.bijective {f : Arrow A B} (T : Sequence f) (l : List I)
    (F : Steps T.previous) (G : Steps T.next)
    (hf : ∀ i, ∀ x ∈ F.layer (i+1), T.previous.op.select l x ∈ F.layer i)
    (hg : ∀ i, ∀ x ∈ G.layer (i+1), T.next.op.select l x ∈ G.layer i) :
    Function.Bijective (f.star l) :=
  A.op.selected_isomorphism B.op T.previous.op T.next.op l T.into.map f.map T.out.map
    T.into.commute f.commute T.out.commute T.left T.right (F.lowering l hf) (G.lowering l hg)


end OddZeta.V3.Character.Cube.Suspension

#lint+ docBlameThm
