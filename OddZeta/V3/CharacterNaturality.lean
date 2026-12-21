module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterLeray

/-! # Naturality of the absolute presentation · v3.0.0

The inverse of the two selected comparison arrows is not included in
the data on coefficients. Transport commutes with each ordinary arrow,
the reset actions and the top torus readout. The same argument applies
to change of coefficients and to an arithmetic action containing the
Tate power from the torus.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube.Suspension

namespace Presentation

variable {z : ℂ} {n : ℕ} {K L E F : Type} [Field K] [Field L]
  [AddCommGroup E] [AddCommGroup F] [Module K E] [Module L F]
  (T : Presentation z n K E)

/-- Künneth decomposition followed by the ordered top torus component. -/
def top : T.tor.V →ₗ[K] E :=
  T.mark.toLinearMap.comp
    ((LinearMap.proj (R := K) (φ := T.pieces.V) Finset.univ).comp T.decompose.map)

/-- Restrict the relative class and read the top coordinate. -/
def read : T.rel.V →ₗ[K] E := T.top.comp T.restrict.map

/-- The selected relative class representing a given marked base vector. -/
def sectionAt (v : E) : (T.rel.op.select (labels n)).range :=
  (LinearEquiv.ofBijective _ T.arrows.1).symm (T.comparison.symm v)

/-- Forgetting the relative condition gives the prescribed inclusion. -/
theorem forget_section (v : E) :
    T.forget.map (T.sectionAt v).val = T.inclusion v :=
  congrArg Subtype.val ((LinearEquiv.ofBijective _ T.arrows.1).apply_symm_apply
    (T.comparison.symm v))

/-- The section has exactly the prescribed top component. -/
theorem read_section (v : E) : T.read (T.sectionAt v).val = v :=
  T.comparison.apply_symm_apply v

/-- Reading on the relative side agrees with the absolute isomorphism. -/
theorem read_eq (x : (T.rel.op.select (labels n)).range) :
    T.comparison (T.forget.star (labels n) x) = T.read x.val := by
  let U := LinearEquiv.ofBijective _ T.arrows.1
  change T.comparison (U x) = _
  unfold comparison
  rw [LinearEquiv.trans_apply, U.symm_apply_apply]
  rfl

/-- The relative selected representative determines the inclusion even
when it is given in an arbitrary compatible system of coefficients. -/
theorem inclusion_read (x : (T.rel.op.select (labels n)).range) :
    T.inclusion (T.read x.val) = T.forget.map x.val := by
  rw [← T.read_eq]
  exact congrArg Subtype.val (T.comparison.symm_apply_apply _)

/-- Injectivity of the top readout on the selected relative space. -/
theorem read_injective {x y : (T.rel.op.select (labels n)).range}
    (h : T.read x.val = T.read y.val) : x = y := by
  apply T.arrows.1.1
  apply T.comparison.injective
  rw [T.read_eq, T.read_eq, h]

/-- An additive transport of ordinary cohomology groups. It may change
coefficient fields, and in the arithmetic case the map on the marked
base includes the action on the top Tate factor. -/
structure Transport (U : Presentation z n L F) where
  /-- Map on relative cohomology. -/
  rel : T.rel.V →+ U.rel.V
  /-- Map on absolute cohomology. -/
  abs : T.abs.V →+ U.abs.V
  /-- Map on the open part with its marked boundary. -/
  tor : T.tor.V →+ U.tor.V
  /-- Map on the original cohomology with the ordered Tate factor. -/
  base : E →+ F
  /-- Naturality of ordinary resets. -/
  reset : ∀ i x, rel (T.rel.op.op i x) = U.rel.op.op i (rel x)
  /-- Naturality of the ordinary forgetful map. -/
  forget : ∀ x, abs (T.forget.map x) = U.forget.map (rel x)
  /-- Naturality of ordinary restriction. -/
  restrict : ∀ x, tor (T.restrict.map x) = U.restrict.map (rel x)
  /-- Naturality of the ordinary Künneth readout. -/
  top : ∀ x, U.top (tor x) = base (T.top x)

namespace Transport

variable {T} {U : Presentation z n L F} (f : T.Transport U)

/-- Additivity and reset equivariance suffice for the two projectors. -/
theorem selected (l : List (Label n)) (x : T.rel.V) :
    f.rel (T.rel.op.select l x) = U.rel.op.select l (f.rel x) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [Resets.select_cons, Resets.select_cons, map_sub, f.reset, ih]

/-- Naturality after passing through the inverse comparison, with no
prior assumption on the selected summands or their inverses. -/
theorem inclusion (v : E) : f.abs (T.inclusion v) = U.inclusion (f.base v) := by
  have hm : f.rel (T.sectionAt v).val ∈ (U.rel.op.select (labels n)).range := by
    obtain ⟨x,hx⟩ := (T.sectionAt v).property
    exact ⟨f.rel x, (f.selected _ x).symm.trans (congrArg f.rel hx)⟩
  let y : (U.rel.op.select (labels n)).range := ⟨_,hm⟩
  have hr : U.read y.val = f.base v := by
    change U.top (U.restrict.map (f.rel (T.sectionAt v).val)) = _
    rw [← f.restrict, f.top]
    exact congrArg f.base (T.read_section v)
  rw [← T.forget_section, f.forget, ← hr, U.inclusion_read]

end Transport

end Presentation

end OddZeta.V3.Character.Cube.Suspension

#lint+ docBlameThm
