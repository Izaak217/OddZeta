module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterSmooth
public import OddZeta.V3.CharacterSuspension

/-! # From the absolute suspension to the marked character extension · v3.0.0

The two absolute groups are the dyadic and complex Betti presentations
of the same smooth suspension. The comparison on the finite face diagram,
compatibility with the original Betti lattice, and transport of the two
algebraic forms are external. The rank-two matrices and the geometric
presentation of that common subobject follow from these inputs.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube

open Baer Suspension
open scoped Restricted

variable {H : Subgroup Gamma} {R : RowTheory H ℚ_[2]}
  {N w : ℕ} {u : Point N} {O : Operations H R}

/-- The ordinary comparisons of the ambient smooth suspension. The
normalization of a top lift is left to the calculation on the residue. -/
structure Absolute (G : Smooth.Admission O) (D : Diagram H w u) where
  /-- The singular presentation with dyadic coefficients. -/
  ar : Presentation (ZMod.stdAddChar (u.angle 1)) w ℚ_[2] D.arithmetic.E
  /-- The same singular presentation with complex coefficients. -/
  bt : Presentation (ZMod.stdAddChar (u.angle 1)) w ℂ (D.arch 1).E
  /-- The common integral and comparison marking of the absolute cohomology. -/
  object : Smooth H ar.abs.V bt.abs.V
  /-- Admissibility of the original absolute smooth system. -/
  admissible : G.smooth object
  /-- The unit has the same rational Betti image in both coefficient fields. -/
  unit : (ar.inclusion D.arithmetic.D.unit, bt.inclusion (D.arch 1).D.unit) ∈ object.rational
  /-- A common rational Betti lift of the marked top with its common cube pairing. -/
  lift : ∃ (x : D.arithmetic.E) (y : (D.arch 1).E) (q : ℚ),
    D.arithmetic.D.res x = D.arithmetic.D.A.generator ∧
    (D.arch 1).D.res y = (D.arch 1).D.A.generator ∧
    D.arithmetic.D.row x = q ∧ (D.arch 1).D.row y = q ∧
    (ar.inclusion x, bt.inclusion y) ∈ object.rational
  /-- Compatibility of the ordinary étale comparison, with all torus factors. -/
  equivariant : ∀ g x, object.act g (ar.inclusion x) =
    tate g.val ^ Fintype.card (Label w) • ar.inclusion (D.action.act g x)
  /-- The volume class under de Rham comparison and the top torus product. -/
  volume : tau ^ Fintype.card (Label w) • bt.inclusion (D.arch 1).D.unit ∈ object.forms
  /-- The logarithmic algebraic form under the same comparison. -/
  form : tau ^ Fintype.card (Label w) • bt.inclusion (D.form 1).omega ∈ object.forms

namespace Absolute

variable {G : Smooth.Admission O} {D : Diagram H w u} (S : Absolute G D)

/-- There are exactly two top torus factors per original coordinate. -/
theorem labels_card (w : ℕ) : Fintype.card (Label w) = 2*w := by
  simp [Label, mul_comm]

/-- Normalizing the rational Betti lift at the cube functional preserves
the common rational structure in the ambient presentation. -/
theorem rational_lift :
    (S.ar.inclusion D.arithmetic.D.lift, S.bt.inclusion (D.arch 1).D.lift) ∈ S.object.rational := by
  obtain ⟨x,y,q,hx,hy,hr,hs,hm⟩ := S.lift
  have he : (S.ar.inclusion x, S.bt.inclusion y) -
      q • (S.ar.inclusion D.arithmetic.D.unit, S.bt.inclusion (D.arch 1).D.unit) =
      (S.ar.inclusion D.arithmetic.D.lift, S.bt.inclusion (D.arch 1).D.lift) := by
    apply Prod.ext
    · change S.ar.inclusion x - (q : ℚ_[2]) • S.ar.inclusion D.arithmetic.D.unit = _
      rw [D.arithmetic.D.change_lift x hx, hr, map_add, map_smul, add_sub_cancel_left]
    · change S.bt.inclusion y - (q : ℂ) • S.bt.inclusion (D.arch 1).D.unit = _
      rw [(D.arch 1).D.change_lift y hy, hs, map_add, map_smul, add_sub_cancel_left]
  rw [← he]
  exact S.object.rational.sub_mem hm (S.object.rational.smul_mem q S.unit)

/-- Arithmetic inclusion of the marked plane in smooth cohomology. -/
def arithmetic := S.ar.inclusion.comp D.arithmetic.D.columns

/-- Complex Betti inclusion of the same plane. -/
def complex := S.bt.inclusion.comp (D.arch 1).D.columns

/-- The selected plane has a common rational basis. -/
theorem common : Smooth.space S.arithmetic S.complex ≤ S.object.rational := by
  apply Submodule.span_le.mpr
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · simpa [arithmetic, complex, Residue.columns] using S.unit
  · obtain rfl := Set.mem_singleton_iff.mp hx
    simpa [arithmetic, complex, Residue.columns] using S.rational_lift

/-- The matrices on this common plane are the upper-triangular matrices
of the original comparison and arithmetic action. -/
theorem frame (hw : 1 < w) :
    Smooth.Frame S.object (Fintype.card (Label w)) S.arithmetic S.complex
      (fun g => plane (D.b g) (tate g.val ^ w)) (plane (D.pairing 1) (tau ^ w)) := by
  refine ⟨S.ar.injective.comp D.arithmetic.D.columns_injective,
    S.bt.injective.comp (D.arch 1).D.columns_injective, S.common, ?_, ?_⟩
  · intro g v
    rw [arithmetic, LinearMap.comp_apply, S.equivariant, Residue.columns_action]
    rfl
  · constructor
    · simpa [plane, complex, Residue.columns] using S.volume
    · have h := S.form
      rw [D.comparison hw, ← D.pairing_eq hw] at h
      simpa [plane, complex, Residue.columns] using h

include S in
/-- The geometric admissibility needed by the marked extension follows
from the smooth presentation, comparison and saturation. -/
theorem geometric (hw : 1 < w) : O.extensions.realized w D.b (D.pairing 1) :=
  G.pair S.admissible (S.frame hw)

end Absolute


end OddZeta.V3.Character.Cube

#lint+ docBlameThm
