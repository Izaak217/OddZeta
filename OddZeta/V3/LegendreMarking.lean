module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreFixed
public import OddZeta.V3.EllipticArithmetic
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreMarking · v3.0.0

The geometric group supplies the fixed points for the arithmetic
Kummer theorem. All remaining Tate plane and comparison data are explicit.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


open Elliptic
open scoped Classical

variable {Γ D : Type} [Group Γ]
  {ρ : Γ →* (V ℚ_[2] ≃ₗ[ℚ_[2]] V ℚ_[2])}
  {σ : Γ →* (Numbers ≃ₐ[ℚ] Numbers)}

/-- Identification of the geometric point group in a Tate plane with
the actual Weierstrass points, compatible with the specified arithmetic action. -/
structure Geometric (p : ℕ) (ρ : Γ →* (V ℚ_[2] ≃ₗ[ℚ_[2]] V ℚ_[2]))
    (σ : Γ →* (Numbers ≃ₐ[ℚ] Numbers)) where
  /-- The classical Tate plane including its arithmetic action. -/
  plane : TatePlane ρ
  /-- Identification with the specified group of geometric points. -/
  points : Points Numbers p ≃+ plane.A
  /-- Compatibility with rational automorphisms. -/
  compatible : ∀ g P, plane.τ g (points P) = points (action p (σ g) P)

namespace Geometric

variable (T : Geometric p ρ σ) {f : D → ℕ}

/-- Lift the explicitly selected displacements to the fixed subgroup. -/
def fixed (hp : 1 < p)
    (hf : ∀ g j, σ g (chosenRoot hp (f j)) = chosenRoot hp (f j))
    (j : D) : rationalPoints T.plane.τ :=
  ⟨T.points (chosenPath hp (f j)),fun g =>
    (T.compatible g _).trans (congrArg T.points (action_chosen hp _ (hf g j)))⟩

/-- The selected rational points have the full integral rank required
in the arithmetic marking. -/
theorem fixed_independent (hp : p.Prime) (hp' : 2 < p) (hi : Function.Injective f)
    (hf : ∀ g j, σ g (chosenRoot hp.one_lt (f j)) = chosenRoot hp.one_lt (f j)) :
    LinearIndependent ℤ (T.fixed hp.one_lt hf) := by
  apply LinearIndependent.of_comp (rationalPoints T.plane.τ).subtype.toIntLinearMap
  exact ((chosen_independent hp hp').comp f hi).map' T.points.toAddMonoidHom.toIntLinearMap
    (LinearMap.ker_eq_bot.mpr T.points.injective)

/-- The marking for any compatible division points and changes of lifts.
The endpoint independence field is now a theorem of the explicit construction. -/
def marking (hp : p.Prime) (hp' : 2 < p) (hi : Function.Injective f)
    (hf : ∀ g j, σ g (chosenRoot hp.one_lt (f j)) = chosenRoot hp.one_lt (f j))
    {c : Γ → D → V ℚ_[2]} (z : Γ → D → V ℤ_[2])
    (hz : T.plane.Lifts (T.fixed hp.one_lt hf) z) (offset : D → V ℚ_[2])
    (hr : ∀ g j, c g j = includeV (z g j) + (ρ g (offset j) - offset j)) :
    Marking ρ c :=
  ⟨T.plane,T.fixed hp.one_lt hf,T.fixed_independent hp hp' hi hf,z,hz,offset,hr⟩

end Geometric


end OddZeta.V3.Legendre

#lint+ docBlameThm
