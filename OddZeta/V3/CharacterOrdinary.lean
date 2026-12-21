module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterAbsolute
public import OddZeta.V3.CharacterRational
public import OddZeta.V3.CharacterDescent

/-! # The smooth realization from ordinary comparisons · v3.0.0

All three presentations use the actual open inverse images and the
ordinary Leray data of the two cones. The hypotheses on coefficients,
arithmetic action and algebraic forms refer to maps before selection.
The common rational lift, equivariance and descent through inverse
comparisons follow from the indicated naturality calculations.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube

open Suspension

variable {H : Subgroup Gamma} {R : RowTheory H ℚ_[2]} {O : Baer.Operations H R}
  {N w : ℕ} {hN : 0 < N} {u : Point N}

/-- One ordinary smooth presentation over each coefficient field, with
its unselected geometric comparisons. -/
structure OrdinaryData (G : Smooth.Admission O) (M : Marked H hN w u) where
  /-- The rational singular sequence of the original pair. -/
  rational : Localization ℚ N (w-1)
  /-- The oriented cube pairs with the volume generator. -/
  one : rational.row rational.unit = 1
  /-- Singular cohomology of the suspension over the rationals. -/
  betti : Ordinary (ZMod.stdAddChar (u.angle 1)) w ℚ rational.E
  /-- Dyadic singular cohomology with the arithmetic comparison. -/
  ar : Ordinary (ZMod.stdAddChar (u.angle 1)) w ℚ_[2] M.arithmetic.E
  /-- Complex singular cohomology with the de Rham comparison. -/
  bt : Ordinary (ZMod.stdAddChar (u.angle 1)) w ℂ (M.arch 1).D.E
  /-- Common lattice, forms and arithmetic action on the absolute group. -/
  object : Smooth H ar.abs.V bt.abs.V
  /-- Smooth absolute admissibility before selecting any subspace. -/
  admissible : G.smooth object
  /-- Passage to dyadic coefficients on the localization sequence. -/
  dyadic : RationalMap rational M.arithmetic
  /-- Passage to complex coefficients on the localization sequence. -/
  complex : RationalMap rational (M.arch 1).D
  /-- The corresponding dyadic comparison on the unselected suspension. -/
  changeA : betti.presentation.Transport ar.presentation
  /-- The corresponding complex comparison on the unselected suspension. -/
  changeB : betti.presentation.Transport bt.presentation
  /-- Agreement on the original relative group with its torus marking. -/
  dyadic_base : ∀ x, changeA.base x = dyadic.send x
  /-- The same agreement over the complex numbers. -/
  complex_base : ∀ x, changeB.base x = complex.send x
  /-- The common absolute Betti lattice spans the rational cohomology. -/
  lattice : ∀ x, (changeA.abs x, changeB.abs x) ∈ object.rational
  /-- Naturality of the arithmetic comparison on the ordinary maps. -/
  action : H → ar.presentation.Transport ar.presentation
  /-- The comparison acts by the arithmetic action on the absolute group. -/
  absolute_action : ∀ g x, (action g).abs x = object.act g x
  /-- Künneth action on the top torus term of the open part. -/
  tate_action : ∀ g x, (action g).base x =
    tate g.val ^ Fintype.card (Label w) • M.action.act g x
  /-- Algebraic frames giving ground-field matrices for ordinary maps. -/
  forms : Presentation.Forms AlgNumbers bt.presentation
  /-- Algebraic forms on the absolute group have the specified comparison. -/
  algebraic : ∀ x, forms.abs.Defined x → x ∈ object.forms
  /-- The original volume class times the ordered torus product is algebraic. -/
  volume : forms.base.Defined (tau ^ Fintype.card (Label w) • (M.arch 1).D.unit)
  /-- The same is true of the logarithmic form on the original pair. -/
  form : forms.base.Defined (tau ^ Fintype.card (Label w) • (M.arch 1).omega)

namespace OrdinaryData

variable {G : Smooth.Admission O} {M : Marked H hN w u} (D : OrdinaryData G M)

/-- Every original common rational vector gives a common rational
absolute vector, before projecting to the top residue. -/
theorem common (x : D.rational.E) :
    (D.ar.presentation.inclusion (D.dyadic.send x),
      D.bt.presentation.inclusion (D.complex.send x)) ∈ D.object.rational := by
  have h := D.lattice (D.betti.presentation.inclusion x)
  rw [D.changeA.inclusion, D.changeB.inclusion, D.dyadic_base, D.complex_base] at h
  exact h

/-- The entire absolute comparison on the original pair with the
prescribed Tate factor. -/
theorem action_inclusion (g : H) (x : M.arithmetic.E) :
    D.object.act g (D.ar.presentation.inclusion x) =
      tate g.val ^ Fintype.card (Label w) • D.ar.presentation.inclusion (M.action.act g x) := by
  rw [← D.absolute_action, (D.action g).inclusion, D.tate_action]
  exact map_smul _ _ _

/-- Assemble the comparison on the two suspensions and the common
rational lift from the ordinary data. -/
def absolute : Absolute G M.diagram where
  ar := D.ar.presentation
  bt := D.bt.presentation
  object := D.object
  admissible := D.admissible
  unit := by
    have h := D.common D.rational.unit
    rw [D.dyadic.unit, D.complex.unit] at h
    exact h
  lift := by
    have h := D.common (D.rational.ambient hN D.one).D.lift
    rw [D.dyadic.lift hN D.one M.unit, D.complex.lift hN D.one (M.arch 1).unit] at h
    refine ⟨M.diagram.arithmetic.D.lift, (M.diagram.arch 1).D.lift, 0,
      M.diagram.arithmetic.D.res_lift, (M.diagram.arch 1).D.res_lift, ?_, ?_, h⟩
    · rw [M.diagram.arithmetic.D.row_lift, Rat.cast_zero]
    · rw [(M.diagram.arch 1).D.row_lift, Rat.cast_zero]
  equivariant := D.action_inclusion
  volume := by
    have h := D.algebraic _ (D.forms.inclusion _ D.volume)
    rw [map_smul] at h
    exact h
  form := by
    have h := D.algebraic _ (D.forms.inclusion _ D.form)
    rw [map_smul] at h
    exact h

include D in
/-- The geometric extension follows from the ordinary smooth data
without any hypothesis on a comparison of selected summands. -/
theorem geometric (hw : 1 < w) :
    O.extensions.realized w M.diagram.b (M.diagram.pairing 1) :=
  D.absolute.geometric hw

end OrdinaryData

end OddZeta.V3.Character.Cube

#lint+ docBlameThm
