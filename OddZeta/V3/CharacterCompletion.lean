module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterFiniteExtension

/-! # Rationalizing the completed extension · v3.0.0

Comparison is specified on geometric fibers. The integral system is
the inverse limit of the finite extensions. Rationalization carries
differences in its twisted line to the corresponding rational line,
and commutes with the action. This supplies the equality of rational
classes without choosing the same section on the two sides.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Motivic

open IntegralExtension

variable {H : Subgroup Gamma} {w : ℕ}

namespace Tower

variable (T : Tower H w)

/-- Inverse limit of the affine fibers above the marked quotient generator. -/
abbrev Sections := {x : ∀ a, (T.level a).Lift //
  ∀ a, T.reduce a (x (a+1)).val = (x a).val}

/-- The constructed point of the inverse limit. -/
def point : T.Sections := ⟨T.sectionAt, T.section_step⟩

/-- The action on the inverse limit, computed componentwise. -/
def move (g : H) (x : T.Sections) : T.Sections where
  val := fun a => ⟨(T.level a).act g (x.val a).val, by
    rw [Extension.trivial, (x.val a).property]⟩
  property a := by simp only [T.equivariant, x.property]

/-- Translation of a compatible lift by an integral vector of the lower line. -/
def translate (x : T.Sections) (z : ℤ_[2]) : T.Sections where
  val := fun a => ⟨(x.val a).val + (T.level a).inc (PadicInt.toZModPow a z), by
    rw [map_add, Extension.zero, add_zero, (x.val a).property]⟩
  property a := by
    simp only [map_add, x.property, T.sub, down, ZMod.castHom_apply,
      PadicInt.cast_toZModPow a _ (Nat.le_succ a)]

/-- The complete arithmetic action at the chosen point is the translation
by the constructed cocycle. -/
theorem move_point (g : H) :
    T.move g T.point = T.translate T.point (T.cochain g) := by
  apply Subtype.ext
  funext a
  apply Subtype.ext
  change (T.level a).act g (T.sectionAt a).val =
    (T.sectionAt a).val + (T.level a).inc (PadicInt.toZModPow a (T.cochain g))
  rw [T.cochain_spec, residue, Extension.entry_spec, add_sub_cancel]

/-- Comparison with the extension after passage to dyadic rational
coefficients. These are the unit and twisted line compatibilities
on the same geometric fiber. -/
structure Rationalization where
  /-- Extension in the rational realization. -/
  ext : Extension H ℚ_[2] (fun g => ((chi g.val).val : ℚ_[2]) ^ w)
  /-- Map on the preimage of the marked quotient unit. -/
  send : T.Sections → ext.Lift
  /-- Equivariance under the Galois group. -/
  equivariant : ∀ g x, (send (T.move g x)).val = ext.act g (send x).val
  /-- Compatibility with the inclusion of the twisted line. -/
  linear : ∀ x z, (send (T.translate x z)).val = (send x).val + ext.inc z

namespace Rationalization

variable {T} (P : T.Rationalization)

/-- In the transported splitting the arithmetic entries are the rational
images of the integral coefficients, before passing to classes. -/
theorem entry (g : H) : P.ext.entry (P.send T.point) g = (T.cochain g : ℚ_[2]) := by
  apply P.ext.inj
  rw [Extension.entry_spec, ← P.equivariant, T.move_point, P.linear, add_sub_cancel_left]

/-- Every rational splitting of the realized extension gives the same
class as the rational image of the integral cocycle. -/
theorem rational_class (x : P.ext.Lift) :
    (coboundary H w).range.mkQ (fun g => (T.cochain g : ℚ_[2])) =
      (coboundary H w).range.mkQ (P.ext.entry x) := by
  obtain ⟨b,hb⟩ := P.ext.change (P.send T.point) x
  apply (Submodule.Quotient.eq _).mpr
  exact ⟨b, funext fun g => (hb g).symm.trans (by rw [P.entry]; rfl)⟩

end Rationalization

end Tower


end OddZeta.V3.Character.Motivic

#lint+ docBlameThm
