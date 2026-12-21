module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSah
public import OddZeta.V3.GeneralMotionSymplecticSpace
public import Mathlib.Data.Fintype.Prod

/-! # Repeated Jacobian factors and the ordinary point criterion · v3.0.0

When the geometric endomorphisms of the one Jacobian are the
integers, the repeated product has the matrix units as a basis.
Their action on the marked tuple is tested one output component at
a time, reducing the criterion to the given independent point classes.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module

variable {Γ K V J : Type} [Group Γ] [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder J] {ρ : Γ →* End K V} {τ : Γ →* Kˣ} {p : Γ → J → V}

open GeneralMotion (Arithmetic Marking)
open Elliptic (rationalPoints)

variable [Fintype J] {L : Type} [Fintype L] {D : Arithmetic Γ L (J × J)}

/-- Component projections of the marked endomorphism translates,
in the rationalized group of points of the single Jacobian. -/
structure Points (D : Arithmetic Γ L (J × J)) where
  /-- The point space of one Jacobian, modulo torsion and with rational coefficients. -/
  W : Type
  /-- The group law. -/
  [add : AddCommGroup W]
  /-- Rational coefficients. -/
  [mod : Module ℚ W]
  /-- The individual marked Abel classes. -/
  w : J → W
  /-- The component projections from the product. -/
  project : J → rationalPoints D.T.τ →+ W
  /-- The chosen basis acts by matrix units. -/
  unit : ∀ i j k, project i (D.points (j,k)) = if j = i then w k else 0

attribute [instance] Points.add Points.mod

/-- Independent Abel classes suffice for the entire product input to Faltings. -/
theorem Points.independent (T : Points D) (hi : LinearIndependent ℚ T.w) :
    LinearIndependent ℤ D.points := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc a
  rcases a with ⟨i,k⟩
  have he := congrArg (T.project i) hc
  rw [map_sum,map_zero,Fintype.sum_prod_type] at he
  rw [Finset.sum_eq_single i] at he
  · have hs : ∑ j, (c (i,j) : ℚ) • T.w j = 0 := by
      simpa only [map_zsmul,T.unit,ite_true,Int.cast_smul_eq_zsmul] using he
    exact Int.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp hi _ hs k)
  · intro j _ h
    simp [T.unit,h]
  · simp
end OddZeta.V3.Symplectic

#lint+ docBlameThm
