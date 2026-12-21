module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterFiber
public import OddZeta.V3.CharacterTateHodge

/-! # Hodge and rational sections from strictness · v3.0.0

At each embedding we use the rational Betti subspace and the highest
Hodge step of the ordinary functor. The two splittings are constructed
from strictness on surjections. Strictness on the unit eliminates the
bottom line at this Hodge level. No logarithmic period is stipulated
for a section of the realized extension.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube.Betti

variable {H : Subgroup Gamma} {N w : ℕ} {hN : 0 < N} {u : Point N}
  {B : Localization ℚ N (w-1)} {D : Marking B} {M : Marked H hN w u} {t : (ZMod N)ˣ}

/-- The membership consequences of strictness, applicable to either
a Betti rational form or a fixed step of the Hodge filtration. -/
structure StrictPart {C : Fiber} (A : Functor C ℂ) where
  /-- Distinguished vectors in each realization. -/
  part : ∀ {X} (x : C.Tag X), Set (A.space x)
  /-- All realized maps preserve the distinguished vectors. -/
  maps : ∀ {X Y} {x : C.Tag X} {y : C.Tag Y} {f : X →ₗ[ℚ] Y}
    (hf : f ∈ C.hom x y) v, v ∈ part x → A.map hf v ∈ part y
  /-- Strictness for an epimorphism. -/
  lift : ∀ {X Y} {x : C.Tag X} {y : C.Tag Y} {f : X →ₗ[ℚ] Y}
    (hf : f ∈ C.hom x y), Function.Surjective f →
    ∀ v ∈ part y, ∃ u ∈ part x, A.map hf u = v
  /-- Strictness for a monomorphism. -/
  reflect : ∀ {X Y} {x : C.Tag X} {y : C.Tag Y} {f : X →ₗ[ℚ] Y}
    (hf : f ∈ C.hom x y), Function.Injective f →
    ∀ u, A.map hf u ∈ part y → u ∈ part x

/-- Comparison on the ordinary Hodge realization of the marked pair. -/
structure Archimedean (D : Marking B) (M : Marked H hN w u) (t : (ZMod N)ˣ) where
  /-- The ordinary exact comparison. -/
  comparison : Comparison D (M.arch t).D
  /-- Strict rational Betti form. -/
  betti : StrictPart comparison.A
  /-- Strict filtration at the weight of the top quotient. -/
  hodge : StrictPart comparison.A
  /-- The ordered Tate generator is rational. -/
  rational : comparison.last.symm 1 ∈ betti.part D.tate
  /-- Its Hodge type gives the indicated filtration level. -/
  filtered : comparison.last.symm 1 ∈ hodge.part D.tate
  /-- The unit object has no vectors of positive Hodge level. -/
  unit : ∀ x ∈ hodge.part D.trivial, x = 0
  /-- The cube is a rational Betti chain on the original pair. -/
  chain : ∀ x ∈ betti.part D.pair, ∃ q : ℚ, (M.arch t).D.row (comparison.pair x) = q
  /-- The filtration step on ambient cohomology. -/
  F : Submodule ℂ (M.arch t).D.E
  /-- Agreement of the pair marking with the filtration. -/
  level : ∀ x, comparison.pair x ∈ F ↔ x ∈ hodge.part D.pair
  /-- The residue preserves the chosen Hodge level with its twist. -/
  residue : ∀ v ∈ F, (M.arch t).D.res v ∈ (M.arch t).hodge.F (w-1)
  /-- The logarithmic form lies at this Hodge level. -/
  logarithmic : (M.arch t).omega ∈ F

namespace Archimedean

variable (U : Archimedean D M t) (S : Sequence D)

/-- Lift a top generator in either of the two prescribed subspaces. -/
theorem lift (P : StrictPart U.comparison.A)
    (hp : U.comparison.last.symm 1 ∈ P.part D.tate) :
    ∃ x ∈ P.part S.object, U.comparison.proj S x = 1 := by
  obtain ⟨x,hx,he⟩ := P.lift S.projection S.surjective _ hp
  refine ⟨x,hx,?_⟩
  change U.comparison.last (U.comparison.A.map S.projection x) = 1
  rw [he, LinearEquiv.apply_symm_apply]

/-- Strictness on the original unit line gives the Hodge bound on the pair. -/
theorem bound (hB : B.row B.unit = 1) (c : ℂ) (hc : c • (M.arch t).D.unit ∈ U.F) : c = 0 := by
  have hi : Function.Injective (Betti.unit B) := by
    intro a b he
    have h := congrArg B.row he
    change B.row (a • B.unit) = B.row (b • B.unit) at h
    simpa only [map_smul, hB, smul_eq_mul, mul_one] using h
  have hm := U.comparison.unit (U.comparison.bottom.symm c)
  rw [LinearEquiv.apply_symm_apply] at hm
  rw [← hm, U.level] at hc
  have hz := U.unit _ (U.hodge.reflect D.inc hi _ hc)
  exact U.comparison.bottom.symm.injective (hz.trans (map_zero _).symm)

/-- The realized extension with rational and filtered splittings obtained
independently from the two strict parts. -/
def extension : HodgeLine where
  V := U.comparison.A.space S.object
  unit := U.comparison.inc S 1
  unit_ne := by
    intro h
    exact one_ne_zero (U.comparison.injective S (h.trans (map_zero _).symm))
  top := U.comparison.proj S
  zero := U.comparison.zero S 1
  ker x hx := by
    obtain ⟨c,hc⟩ := (U.comparison.exact S x).mp hx
    exact ⟨c, by rw [← map_smul, smul_eq_mul, mul_one, hc]⟩
  betti := (U.lift S U.betti U.rational).choose
  betti_top := (U.lift S U.betti U.rational).choose_spec.2
  filtered := (U.lift S U.hodge U.filtered).choose
  filtered_top := (U.lift S U.hodge U.filtered).choose_spec.2

/-- The ordinary comparison map with its top filtration and markings. -/
def hodgeMap (hB : B.row B.unit = 1) : HodgeMap M t where
  ext := U.extension S
  send := U.comparison.send S
  unit := (U.comparison.lower S 1).trans (one_smul _ _)
  top := U.comparison.upper S
  rational := U.chain _ (U.betti.maps S.morphism _
    (U.lift S U.betti U.rational).choose_spec.1)
  F := U.F
  bound := U.bound hB
  residue := U.residue
  logarithmic := U.logarithmic
  filtered := (U.level _).mpr (U.hodge.maps S.morphism _
    (U.lift S U.hodge U.filtered).choose_spec.1)

end Archimedean

end OddZeta.V3.Character.Cube.Betti

#lint+ docBlameThm
