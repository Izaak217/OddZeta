module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreIndependence
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreRank · v3.0.0

Rationalization of the integral rank criterion. This permits
the elliptic logarithm statement to use the actual span in the tensor
product, even when the point group has torsion.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


open TensorProduct

variable {I J A B : Type*} [AddCommGroup A] [AddCommGroup B] {P : I → A}

/-- Restriction to any injectively indexed subfamily. -/
theorem IndependentModTorsion.comp (h : IndependentModTorsion P)
    (f : J → I) (hf : Function.Injective f) :
    IndependentModTorsion (P ∘ f) := by
  rw [independent_iff] at h ⊢
  exact h.comp f hf

/-- Independence persists in any group receiving an injective homomorphism. -/
theorem IndependentModTorsion.map (h : IndependentModTorsion P)
    (f : A →+ B) (hf : Function.Injective f) :
    IndependentModTorsion (f ∘ P) := by
  rw [independent_iff] at h ⊢
  exact h.map' f.toIntLinearMap (LinearMap.ker_eq_bot.mpr hf)

/-- Linear independence in the rationalized point group. -/
theorem IndependentModTorsion.rational (h : IndependentModTorsion P) :
    LinearIndependent ℚ (fun i => (1:ℚ) ⊗ₜ[ℤ] P i) := by
  rw [independent_iff] at h
  exact h.of_isLocalizedModule ℚ (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ A 1)

/-- A finite sublist has rational rank equal to its length. -/
theorem IndependentModTorsion.finrank (h : IndependentModTorsion P)
    [Fintype J] (f : J → I) (hf : Function.Injective f) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range (fun j => (1:ℚ) ⊗ₜ[ℤ] P (f j)))) =
      Fintype.card J :=
  finrank_span_eq_card ((h.comp f hf).rational)


end OddZeta.V3.Legendre

#lint+ docBlameThm
