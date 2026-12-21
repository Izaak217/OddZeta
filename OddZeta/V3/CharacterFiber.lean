module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterBettiKernel

/-! # Exact realization of the marked geometric sequences · v3.0.0

Realization is supplied on all objects and arrows of the ambient
category. Its exactness is used on a short exact sequence before any
choice of arithmetic or Hodge section. The unit and top comparisons
are required only on the original localization sequence. Their
compatibility with each extension follows by functoriality.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube.Betti

variable {N d : ℕ} {K : Type} [Field K] {B : Localization ℚ N d}
  {D : Marking B} {L : Localization K N d}

/-- The properties of an exact realization functor used on ordinary
objects and their morphisms. -/
structure Functor (C : Fiber) (K : Type) [Field K] where
  /-- Underlying realization space. -/
  space : ∀ {X}, C.Tag X → Space K
  /-- Map of a realized morphism. -/
  map : ∀ {X Y} {x : C.Tag X} {y : C.Tag Y} {f : X →ₗ[ℚ] Y},
    f ∈ C.hom x y → space x →ₗ[K] space y
  /-- Composition of two realized maps. -/
  comp : ∀ {X Y Z} {x : C.Tag X} {y : C.Tag Y} {z : C.Tag Z}
    {g : Y →ₗ[ℚ] Z} {f : X →ₗ[ℚ] Y} (hg : g ∈ C.hom y z) (hf : f ∈ C.hom x y) v,
    map (C.comp hg hf) v = map hg (map hf v)
  /-- Left exactness on a monomorphism. -/
  inj : ∀ {X Y} {x : C.Tag X} {y : C.Tag Y} {f : X →ₗ[ℚ] Y} (hf : f ∈ C.hom x y),
    Function.Injective f → Function.Injective (map hf)
  /-- Right exactness on an epimorphism. -/
  onto : ∀ {X Y} {x : C.Tag X} {y : C.Tag Y} {f : X →ₗ[ℚ] Y} (hf : f ∈ C.hom x y),
    Function.Surjective f → Function.Surjective (map hf)
  /-- Exactness at the middle object. -/
  exact : ∀ {X Y Z} {x : C.Tag X} {y : C.Tag Y} {z : C.Tag Z}
    {g : Y →ₗ[ℚ] Z} {f : X →ₗ[ℚ] Y} (hg : g ∈ C.hom y z) (hf : f ∈ C.hom x y),
    (∀ v, g v = 0 ↔ ∃ u, f u = v) →
    ∀ v, map hg v = 0 ↔ ∃ u, map hf u = v

namespace Functor

variable {C : Fiber} (A : Functor C K)

/-- Equalities of underlying Betti arrows are transported by a faithful
description of the morphism spaces. -/
theorem equal {X Y} {x : C.Tag X} {y : C.Tag Y} {f g : X →ₗ[ℚ] Y}
    (hf : f ∈ C.hom x y) (hg : g ∈ C.hom x y) (h : ∀ v, f v = g v) :
    A.map hf = A.map hg := by
  obtain rfl := LinearMap.ext h
  rfl

end Functor

/-- Comparison on the original pair and its two outermost Tate markings. -/
structure Comparison (D : Marking B) (L : Localization K N d) where
  /-- Exact realization functor of the category. -/
  A : Functor D.fiber K
  /-- Trivial realization in the standard frame. -/
  bottom : A.space D.trivial ≃ₗ[K] K
  /-- Tate realization in the ordered product frame. -/
  last : A.space D.tate ≃ₗ[K] K
  /-- Natural marking of the original pair. -/
  pair : A.space D.pair ≃ₗ[K] L.E
  /-- Comparison on the unit morphism. -/
  unit : ∀ v, pair (A.map D.inc v) = bottom v • L.unit
  /-- Comparison on the composite of the residue and the ordered quotient. -/
  top : ∀ v, L.tower.top d (L.res (pair v)) =
    last (A.map (D.fiber.comp D.top D.res) v)

namespace Comparison

variable (U : Comparison D L) (S : Sequence D)

/-- Inclusion in the realized extension. -/
def inc : K →ₗ[K] U.A.space S.object :=
  (U.A.map S.inclusion).comp U.bottom.symm.toLinearMap

/-- Projection in the realized extension. -/
def proj : U.A.space S.object →ₗ[K] K :=
  U.last.toLinearMap.comp (U.A.map S.projection)

/-- The realized map from the extension to the ordinary pair. -/
def send : U.A.space S.object →ₗ[K] L.E :=
  U.pair.toLinearMap.comp (U.A.map S.morphism)

/-- Inclusion of the realized unit is injective. -/
theorem injective : Function.Injective (U.inc S) :=
  (U.A.inj S.inclusion S.injective).comp U.bottom.symm.injective

/-- Every realized quotient vector lifts. -/
theorem surjective : Function.Surjective (U.proj S) :=
  U.last.surjective.comp (U.A.onto S.projection S.surjective)

/-- Exactness at the middle term, expressed in the prescribed frames. -/
theorem exact (x : U.A.space S.object) :
    U.proj S x = 0 ↔ ∃ c, U.inc S c = x := by
  have h : ∀ v, S.proj v = 0 ↔ ∃ u, S.inc u = v := by
    intro v
    refine ⟨S.exact v, ?_⟩
    rintro ⟨u,rfl⟩
    exact S.zero u
  rw [proj, LinearMap.comp_apply, LinearEquiv.coe_coe, map_eq_zero_iff _ U.last.injective,
    U.A.exact S.projection S.inclusion h]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨U.bottom u, by rw [inc, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, hu]⟩
  · rintro ⟨u,hu⟩
    exact ⟨U.bottom.symm u, hu⟩

/-- The realized composite vanishes. -/
theorem zero (c : K) : U.proj S (U.inc S c) = 0 :=
  (U.exact S _).mpr ⟨c,rfl⟩

/-- The comparison is the prescribed unit on the lower endpoint. -/
theorem lower (c : K) : U.send S (U.inc S c) = c • L.unit := by
  have he := U.A.equal (D.fiber.comp S.morphism S.inclusion) D.inc S.lower
  change U.pair (U.A.map S.morphism (U.A.map S.inclusion (U.bottom.symm c))) = _
  rw [← U.A.comp, he, U.unit, LinearEquiv.apply_symm_apply]

/-- The comparison gives the ordered top quotient on the upper endpoint. -/
theorem upper (x : U.A.space S.object) :
    L.tower.top d (L.res (U.send S x)) = U.proj S x := by
  have he := U.A.equal (D.fiber.comp (D.fiber.comp D.top D.res) S.morphism)
    S.projection S.upper
  change L.tower.top d (L.res (U.pair (U.A.map S.morphism x))) = _
  rw [U.top, ← U.A.comp, he]
  rfl

end Comparison

end OddZeta.V3.Character.Cube.Betti

#lint+ docBlameThm
