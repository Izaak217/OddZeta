module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterHomeomorphism
public import OddZeta.V3.CharacterActionSpace

/-! # The two comparison arrows on arbitrarily small patches · v3.0.0

The cohomological inputs are homotopy invariance, the map of an empty
pair, and invariance under the identity homeomorphism between the whole
inverse image and its open part when they coincide. The vanishing of
the selected local mapping cones is deduced for every cohomological
degree.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube.Suspension

variable {I K X : Type} [Field K] [TopologicalSpace X]

/-- Standard pullback rules on relative cohomology. -/
structure Relative (A : ActionSpace I K) (D : X → Prop) where
  /-- Pullback by maps of pairs. -/
  pull : ∀ f : C(X,X), (∀ x, D x → D (f x)) → Module.End K A.V
  /-- The identity induces the identity. -/
  one : ∀ x, pull (ContinuousMap.id X) (fun _ h => h) x = x
  /-- Invariance under homotopies of pairs. -/
  hom : ∀ (f g : C(X,X)) hf hg, ContinuousMap.HomotopyWith f g
    (fun u => ∀ x, D x → D (u x)) → pull f hf = pull g hg
  /-- Factoring through the boundary annihilates relative cohomology. -/
  boundary : ∀ (f : C(X,X)) hf, (∀ x, D (f x)) → pull f hf = 0

/-- A pair retracting into the boundary has zero relative cohomology. -/
theorem Relative.zero {A : ActionSpace I K} {D : X → Prop} (U : Relative A D)
    (R : Contraction D) (l : List I) : A.op.select l = 0 := by
  have hd : ∀ x, D x → D (R.limit x) := fun x _ => R.lands x
  have he := U.hom _ _ hd (fun _ h => h) R.hom
  rw [U.boundary _ _ R.lands] at he
  apply LinearMap.ext
  intro x
  exact (U.one _).symm.trans (DFunLike.congr_fun he.symm _)

variable {n : ℕ} {z : ℂ} {e : Fin n → Bool} {c : Fin n → ℂ}

namespace Patch

variable (P : Patch z e c)

/-- Away from the boundary the inclusion of the open inverse image has
a continuous inverse which does not change the point. -/
noncomputable def away (hc : ∀ i, c i ≠ 0) : P.Over ≃ₜ P.OpenOver where
  toFun x := ⟨⟨x.val, P.open_of_disjoint hc x.val x.property⟩,x.property⟩
  invFun x := ⟨x.val.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- The three groups in one local cohomological degree and the two arrows.
Absolute reset actions are read in the full chart using the indicated
homeomorphism. -/
structure Local (K : Type) [Field K] where
  /-- Relative group before deleting any first components. -/
  full : ActionSpace (Label n) K
  /-- Absolute cohomology before deletion. -/
  abs : ActionSpace (Label n) K
  /-- Relative cohomology of the open part. -/
  tor : ActionSpace (Label n) K
  /-- Forgetting the relative condition. -/
  forget : Arrow full abs
  /-- Restriction to the open part. -/
  restrict : Arrow full tor
  /-- Homotopy rules for the relative full chart. -/
  total : Relative full (fun p : P.Total => ∃ j, products p.val j = 0)
  /-- Homotopy rules for the relative open chart. -/
  free : Relative tor (fun p : P.Free => ∃ j, p.1.val j = 0)
  /-- Absolute pullback. -/
  pull : C(P.Total,P.Total) → Module.End K abs.V
  /-- The absolute identity acts as the identity. -/
  one : ∀ x, pull (ContinuousMap.id P.Total) x = x
  /-- Absolute homotopy invariance. -/
  hom : ∀ f g : C(P.Total,P.Total), f.Homotopic g → pull f = pull g
  /-- Identification of geometric resets in these coordinates. -/
  action : ∀ (i : Fin n) (f : C(P.Total,P.Total)),
    (∀ p, P.totalEquiv.symm (f p) = P.overReset (i,e i) (P.totalEquiv.symm p)) →
      abs.op.op (i,e i) = pull f
  /-- Forgetting an empty boundary is an isomorphism. -/
  empty : (∀ p : P.Over, ¬ boundary p.val) → Function.Bijective forget.map
  /-- Homeomorphism invariance for the actual inclusion. -/
  openIso : ∀ H : P.Over ≃ₜ P.OpenOver, (∀ p, (H p).val.val = p.val) →
    Function.Bijective restrict.map

variable {P}

/-- Pair contraction, identity reset and the off-boundary chart identify
both comparison maps on selected cohomology. -/
theorem Local.bijective (U : P.Local K) (l : List (Label n)) (hl : ∀ i, i ∈ l) :
    Function.Bijective (U.forget.star l) ∧ Function.Bijective (U.restrict.star l) := by
  by_cases h : ∀ i, c i ≠ 0
  · have he : ∀ p : P.Over, ¬ boundary p.val := by
      intro p hb
      have h' := (P.total_boundary (P.totalEquiv p)).mp (by simpa using hb)
      obtain ⟨i, hi⟩ := h'
      exact h i (P.stable _ (P.totalEquiv p).property i hi)
    exact ⟨U.forget.restrict_bijective l (U.empty he),
      U.restrict.restrict_bijective l (U.openIso (P.away h) (fun _ => rfl))⟩
  obtain ⟨i, hi⟩ := not_forall.mp h
  have hz : c i = 0 := not_not.mp hi
  have ht := U.total.zero (P.totalContraction hz) l
  have ha : U.abs.op.select l = 0 := by
    apply U.abs.op.vanishes l (hl (i,e i))
    intro v
    rw [U.action i _ (P.total_reset i), U.hom _ _ (P.reset_homotopic hz), U.one]
  exact ⟨U.forget.restrict_empty l ht ha,
    U.restrict.restrict_empty l ht (U.free.zero (P.freeContraction hz) l)⟩

/-- Consecutive local degrees and the associated comparison cones. -/
structure Consecutive (P : Patch z e c) (K : Type) [Field K] where
  /-- First cohomological degree. -/
  first : P.Local K
  /-- Its successor. -/
  second : P.Local K
  /-- The cone of forgetting the boundary. -/
  forget : Cone first.forget second.forget
  /-- The cone of restricting to the open part. -/
  restrict : Cone first.restrict second.restrict

/-- Both comparison cones vanish after selection at every adapted patch. -/
theorem Consecutive.vanish (U : P.Consecutive K) (l : List (Label n)) (hl : ∀ i, i ∈ l) :
    U.forget.middle.op.select l = 0 ∧ U.restrict.middle.op.select l = 0 := by
  obtain ⟨hf,hg⟩ := U.first.bijective l hl
  obtain ⟨hf',hg'⟩ := U.second.bijective l hl
  exact ⟨U.forget.vanish l hf.2 hf'.1, U.restrict.vanish l hg.2 hg'.1⟩

end Patch


end OddZeta.V3.Character.Cube.Suspension

#lint+ docBlameThm
