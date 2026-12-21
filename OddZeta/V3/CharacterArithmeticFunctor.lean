module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterFiber
public import OddZeta.V3.CharacterTateArithmetic

/-! # Twisted arithmetic extensions from the ambient functor · v3.0.0

The ordinary arithmetic functor acts naturally on every morphism. Its
markings concern only the unit, the Tate line and the full original
pair. Given a Betti short exact sequence we construct the twisted
extension, check the endpoint actions, and produce its comparison map.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube.Betti

open Motivic

variable {H : Subgroup Gamma} {N w : ℕ} {hN : 0 < N} {u : Point N}
  {B : Localization ℚ N (w-1)} {D : Marking B} {M : Marked H hN w u}

/-- Exact arithmetic functor with the arithmetic markings before selection. -/
structure Arithmetic (D : Marking B) (M : Marked H hN w u) where
  /-- Comparison on the ordinary localization. -/
  comparison : Comparison D M.arithmetic
  /-- Arithmetic action on each realized object. -/
  act : ∀ {X} (x : D.fiber.Tag X), H → Module.End ℚ_[2] (comparison.A.space x)
  /-- Group composition of actions. -/
  comp : ∀ {X} (x : D.fiber.Tag X) g h v, act x (g*h) v = act x g (act x h v)
  /-- All realized morphisms are equivariant. -/
  natural : ∀ {X Y} {x : D.fiber.Tag X} {y : D.fiber.Tag Y} {f : X →ₗ[ℚ] Y}
    (hf : f ∈ D.fiber.hom x y) g v,
    act y g (comparison.A.map hf v) = comparison.A.map hf (act x g v)
  /-- Trivial line action in the bottom marking. -/
  unit : ∀ g v, act D.trivial g v = v
  /-- Tate action in the top marking. -/
  top : ∀ g v, comparison.last (act D.tate g v) = tate g.val ^ w * comparison.last v
  /-- Arithmetic comparison on the full ordinary pair. -/
  pair : ∀ g x, comparison.pair (act D.pair g x) = M.action.act g (comparison.pair x)
  /-- Arithmetic functor on all residue pairs. -/
  tower : TateTower H M.arithmetic.tower
  /-- The action on the last residue degree is the prescribed quotient action. -/
  quotient : ∀ g v, tower.act (w-1) g v = M.action.quot g v

namespace Arithmetic

variable (U : Arithmetic D M) (S : Sequence D)

/-- Undoing the Tate character in the realization of the extension. -/
def twistedAct (g : H) : Module.End ℚ_[2] (U.comparison.A.space S.object) :=
  ((chi g.val).val : ℚ_[2]) ^ w • U.act S.object g

/-- The twisted action respects the group law. -/
theorem comp_twisted (g h : H) (x : U.comparison.A.space S.object) :
    U.twistedAct S (g*h) x = U.twistedAct S g (U.twistedAct S h x) := by
  simp only [twistedAct, LinearMap.smul_apply, Subgroup.coe_mul, map_mul,
    Units.val_mul, PadicInt.coe_mul, mul_pow, U.comp, map_smul, smul_smul]
  rw [mul_comm]

/-- The included unit becomes the positive Tate twist. -/
theorem unit_twisted (g : H) (c : ℚ_[2]) :
    U.twistedAct S g (U.comparison.inc S c) =
      U.comparison.inc S (((chi g.val).val : ℚ_[2]) ^ w * c) := by
  change ((chi g.val).val : ℚ_[2]) ^ w • U.act S.object g
    (U.comparison.A.map S.inclusion (U.comparison.bottom.symm c)) = _
  rw [U.natural, U.unit]
  exact (map_smul (U.comparison.inc S) _ c).symm

/-- The ordered quotient becomes trivial. -/
theorem top_twisted (g : H) (x : U.comparison.A.space S.object) :
    U.comparison.proj S (U.twistedAct S g x) = U.comparison.proj S x := by
  rw [twistedAct, LinearMap.smul_apply, map_smul, smul_eq_mul]
  change ((chi g.val).val : ℚ_[2]) ^ w * U.comparison.last
    (U.comparison.A.map S.projection (U.act S.object g x)) = _
  rw [← U.natural, U.top, ← mul_assoc, twist_mul, one_mul]
  rfl

/-- The realized map is equivariant with the original action after
accounting for the one common twist. -/
theorem send_twisted (g : H) (x : U.comparison.A.space S.object) :
    U.comparison.send S (U.twistedAct S g x) =
      ((chi g.val).val : ℚ_[2]) ^ w • M.action.act g (U.comparison.send S x) := by
  rw [twistedAct, LinearMap.smul_apply, map_smul]
  change ((chi g.val).val : ℚ_[2]) ^ w • U.comparison.pair
    (U.comparison.A.map S.morphism (U.act S.object g x)) = _
  rw [← U.natural, U.pair]
  rfl

/-- The ordinary short exact sequence in the rational arithmetic realization. -/
def extension : Motivic.Extension H ℚ_[2] (fun g => ((chi g.val).val : ℚ_[2]) ^ w) where
  E := {carrier := U.comparison.A.space S.object}
  inc := (U.comparison.inc S).toAddMonoidHom
  proj := (U.comparison.proj S).toAddMonoidHom
  inj := U.comparison.injective S
  zero := U.comparison.zero S
  ker x := (U.comparison.exact S x).mp
  onto := U.comparison.surjective S 1
  act g := (U.twistedAct S g).toAddMonoidHom
  comp := U.comp_twisted S
  twist := U.unit_twisted S
  trivial := U.top_twisted S

/-- Realization of the third arrow of the Betti sequence gives the map
to the ordinary relative arithmetic system. -/
def arithmeticMap : ArithmeticMap M where
  ext := U.extension S
  send := (U.comparison.send S).toAddMonoidHom
  unit := U.comparison.lower S
  top := U.comparison.upper S
  natural := U.send_twisted S
  tower := U.tower
  quotient := U.quotient

end Arithmetic

end OddZeta.V3.Character.Cube.Betti

#lint+ docBlameThm
