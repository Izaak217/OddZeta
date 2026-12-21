module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterTateLine
public import OddZeta.V3.CharacterCompletion
public import OddZeta.V3.CharacterAbsoluteSource
import Mathlib.Tactic.Ring

/-! # The arithmetic marking from comparison on the entire pair · v3.0.0

A map from the realized extension to the original ambient pair is
specified only on the unit, the final ordered quotient, and the group
action. In particular neither its selected image nor its upper entry
is assumed. The twisted top line is identified by arithmetic uniqueness.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube

open Motivic

variable {H : Subgroup Gamma} {N w : ℕ} {hN : 0 < N} {u : Point N}

/-- Comparison of the two geometric fibers before applying the
projection to a chosen two-dimensional subobject. -/
structure ArithmeticMap (M : Marked H hN w u) where
  /-- Rational arithmetic realization of the motivic extension. -/
  ext : Motivic.Extension H ℚ_[2] (fun g => ((chi g.val).val : ℚ_[2]) ^ w)
  /-- Its map to the twisted ambient realization of the relative pair. -/
  send : ext.E →+ M.arithmetic.E
  /-- Comparison carries the marked unit into the geometric unit. -/
  unit : ∀ c, send (ext.inc c) = c • M.arithmetic.unit
  /-- The top quotient is read in the prescribed order on the open torus. -/
  top : ∀ x, M.arithmetic.tower.top (w-1) (M.arithmetic.res (send x)) = ext.proj x
  /-- Compatibility with the Galois action, before removal of the Tate twist. -/
  natural : ∀ g x, send (ext.act g x) =
    ((chi g.val).val : ℚ_[2]) ^ w • M.action.act g (send x)
  /-- Arithmetic action on all dimensions of the marked relative torus. -/
  tower : TateTower H M.arithmetic.tower
  /-- Agreement with the full residue action at the specified dimension. -/
  quotient : ∀ g v, tower.act (w-1) g v = M.action.quot g v

namespace ArithmeticMap

variable {M : Marked H hN w u} (D : ArithmeticMap M)

/-- Applying comparison to a difference of sections gives the full
ambient equality before applying any marked functional. -/
theorem difference (x : D.ext.Lift) (g : H) :
    D.ext.entry x g • M.arithmetic.unit =
      ((chi g.val).val : ℚ_[2]) ^ w • (show M.arithmetic.E from M.action.act g (D.send x.val)) - D.send x.val := by
  rw [← D.unit, Extension.entry_spec, map_sub, D.natural]
  rfl

/-- The transported residue necessarily transforms with the top Tate character. -/
theorem eigen (x : D.ext.Lift) (g : H) :
    D.tower.act (w-1) g (M.arithmetic.res (D.send x.val)) =
      tate g.val ^ w • M.arithmetic.res (D.send x.val) := by
  have h := congrArg M.arithmetic.res (D.difference x g)
  rw [map_smul, M.arithmetic.zero, smul_zero, map_sub, map_smul, eq_comm, sub_eq_zero] at h
  rw [D.quotient]
  refine Eq.trans (M.action.res g (D.send x.val)).symm ?_
  conv_rhs => rw [← h, smul_smul, mul_comm, twist_mul, one_smul]
  rfl

/-- The arithmetic image of any section has the marked top residue. -/
theorem generator (hw : 1 < w) (hf : H.index ≠ 0) (x : D.ext.Lift) :
    M.diagram.arithmetic.D.res (D.send x.val) = M.diagram.arithmetic.D.A.generator := by
  have he := (D.tower.unique hN hf (M.arithmetic.res (D.send x.val))).mp
    (fun g => by rw [Nat.sub_add_cancel (le_of_lt hw)]; exact D.eigen x g)
  rw [D.top, x.property, one_smul] at he
  exact he

/-- The ordinary twisting convention identifies the coefficients, not
only the cohomology classes, for a transported splitting. -/
theorem coefficient (x : D.ext.Lift) (g : H) :
    D.ext.entry x g = ((chi g.val).val : ℚ_[2]) ^ w * M.action.atLift (D.send x.val) g := by
  have h := congrArg M.arithmetic.row (D.difference x g)
  rw [map_smul, M.unit, smul_eq_mul, mul_one, map_sub, map_smul, smul_eq_mul] at h
  change D.ext.entry x g = ((chi g.val).val : ℚ_[2]) ^ w * M.arithmetic.row
    ((show M.arithmetic.E from M.action.act g (D.send x.val)) - tate g.val ^ w • D.send x.val)
  rw [h, map_sub, map_smul, smul_eq_mul, mul_sub, ← mul_assoc, twist_mul, one_mul]

/-- In particular the twisted class is the one computed on the actual
relative ambient system. -/
theorem class_eq (x : D.ext.Lift) :
    (coboundary H w).range.mkQ (D.ext.entry x) = twisted w
      (M.diagram.action.atLift (D.send x.val)) :=
  congrArg (coboundary H w).range.mkQ (funext (D.coefficient x))

end ArithmeticMap


end OddZeta.V3.Character.Cube

#lint+ docBlameThm
