module

import Batteries.Tactic.Lint
public import OddZeta.V3.CompactGenerate
public import OddZeta.V3.GeneralMotionSymplecticSpread

/-! # Rational symplectic markings up to a common Tate scale · v3.0.0

The comparison of pairings may involve a single nonzero scalar.
The parameter of every rational transvection is corrected by the
inverse scalar. No rationality of the comparison field is required.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Sp slide Perfect)
open GeneralMotion (Regular PolynomialMap)

variable {K V V₀ : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup V₀] [Module ℚ V₀]
    {P₀ : Form ℚ V₀} {P : Form K V}

/-- Scalar extension of a marked compact space, with one common change
of Tate basis. No density hypothesis is part of the marking. -/
structure RationalMark (P₀ : Form ℚ V₀) (P : Form K V) where
  /-- The comparison on rational vectors. -/
  vec : V₀ →+ V
  /-- Rational linearity. -/
  scale : ∀ (a : ℚ) x, vec (a • x) = (a : K) • vec x
  /-- The marked vectors span after scalar extension. -/
  spans : Submodule.span K (Set.range vec) = ⊤
  /-- The comparison on rational operators. -/
  op : End ℚ V₀ → End K V
  /-- Operator marking on the original vectors. -/
  apply : ∀ m x, op m (vec x) = vec (m x)
  /-- Common change of Tate basis. -/
  factor : K
  /-- The change is invertible. -/
  nonzero : factor ≠ 0
  /-- All pairings use the same Tate basis. -/
  pairing : ∀ x y, P.ψ (vec x) (vec y) = factor * (P₀.ψ x y : K)

namespace RationalMark

variable (M : RationalMark P₀ P)

/-- The marked identity operator is the identity. -/
theorem one : M.op 1 = 1 := by
  apply LinearMap.ext_on_range M.spans
  intro x
  rw [M.apply]
  rfl

/-- The marking is compatible with composition of operators. -/
theorem mul (a b : End ℚ V₀) : M.op (a*b) = M.op a * M.op b := by
  apply LinearMap.ext_on_range M.spans
  intro x
  rw [M.apply,mul_apply_eq_comp,mul_apply_eq_comp,M.apply,M.apply]

/-- Rational symplectic operators become symplectic after extension. -/
theorem isometry {a : End ℚ V₀} (h : a ∈ Sp P₀) : M.op a ∈ Sp P := by
  have hline (v : V₀) : (P.ψ (M.op a (M.vec v))).comp (M.op a) = P.ψ (M.vec v) := by
    apply LinearMap.ext_on_range M.spans
    intro w
    rw [LinearMap.comp_apply,M.apply,M.apply,M.pairing,M.pairing,h]
  have hall (v : V) : (P.ψ (M.op a v)).comp (M.op a) = P.ψ v := by
    apply LinearMap.ext_on_range M.spans
    intro w
    have he := DFunLike.congr_fun (hline w) v
    rw [LinearMap.comp_apply] at he
    rw [LinearMap.comp_apply,P.skew (M.op a v),he,P.skew v]
  exact fun x y => DFunLike.congr_fun (hall x) y

/-- The rational transvection parameter is rescaled by the inverse
change of Tate basis, irrespective of the chosen rational vector. -/
theorem transvection [CharZero K] (x : V₀) (a : ℚ) :
    M.op (slide P₀ x a) = slide P (M.vec x) ((a : K) * M.factor⁻¹) := by
  apply LinearMap.ext_on_range M.spans
  intro y
  rw [M.apply,Compact.slide_apply,Compact.slide_apply,map_add,M.scale,M.pairing,
    Rat.cast_mul,mul_assoc,inv_mul_cancel_left₀ M.nonzero]

end RationalMark
end OddZeta.V3.Symplectic

#lint+ docBlameThm
