module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterContinuity
import Mathlib.Tactic.Ring

/-! # Finite continuous H¹ and its inclusion in cochains modulo boundaries · v3.0.0

The external finite comparison is used in continuous Galois cohomology.
Its injection into the larger algebraic quotient used to clear
denominators is constructed explicitly.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Motivic

open IntegralExtension
open scoped Topology

variable {H : Subgroup Gamma} {w a : ℕ}

/-- Locally constant crossed homomorphisms with the specified finite character. -/
def cycles (H : Subgroup Gamma) (w a : ℕ) :
    Submodule (ZMod (2^a)) (H → ZMod (2^a)) where
  carrier := {f | (∀ g, ∀ᶠ k in 𝓝 g, f k = f g) ∧
    ∀ g h, f (g*h) = f g + factor H w a g * f h}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    constructor
    · intro x
      filter_upwards [hf.1 x, hg.1 x] with y hy hy'
      simp only [Pi.add_apply, hy, hy']
    · intro x y
      simp only [Pi.add_apply, hf.2, hg.2]
      ring
  smul_mem' := by
    intro c f hf
    constructor
    · intro x
      filter_upwards [hf.1 x] with y hy
      simp only [Pi.smul_apply, hy]
    · intro x y
      simp only [Pi.smul_apply, smul_eq_mul, hf.2]
      ring

/-- Every coboundary is a locally constant cocycle in the Krull topology. -/
theorem boundary_mem (u : ZMod (2^a)) :
    boundary H w a u ∈ cycles H w a := by
  constructor
  · intro g
    filter_upwards [cyclotomic_local a g] with k hk
    change PadicInt.toZModPow a ((chi k.val).val ^ w - 1) * u =
      PadicInt.toZModPow a ((chi g.val).val ^ w - 1) * u
    rw [map_sub, map_sub, map_pow, map_pow, hk]
  · intro g h
    simp only [boundary, LinearMap.coe_mk, AddHom.coe_mk, factor, Subgroup.coe_mul, map_mul,
      Units.val_mul, map_sub, map_one, mul_pow]
    ring

/-- Principal crossed homomorphisms inside the cocycles. -/
def principal (H : Subgroup Gamma) (w a : ℕ) : Submodule (ZMod (2^a)) (cycles H w a) :=
  (boundary H w a).range.comap (cycles H w a).subtype

/-- First continuous cohomology for the discrete finite twist. -/
abbrev First (H : Subgroup Gamma) (w a : ℕ) := (cycles H w a) ⧸ principal H w a

/-- Forgetting the crossed and continuity conditions. -/
def forget (H : Subgroup Gamma) (w a : ℕ) : First H w a →ₗ[ZMod (2^a)] Classes H w a :=
  (principal H w a).mapQ (boundary H w a).range (cycles H w a).subtype le_rfl

/-- The inclusion into the larger quotient loses no classes. -/
theorem forget_injective : Function.Injective (forget H w a) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v
  obtain ⟨x,hx⟩ := (principal H w a).mkQ_surjective v
  rw [← hx, Submodule.mkQ_apply]
  change (Submodule.Quotient.mk x.val : Classes H w a) = 0 → _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
  exact id

/-- Connecting cocycle of a finite arithmetic extension with locally
constant action. -/
def connecting (D : Extension H (ZMod (2^a)) (factor H w a))
    (h : ∀ (g : H) x, ∀ᶠ k in 𝓝 g, D.act k x = D.act g x)
    (x : D.Lift) : cycles H w a :=
  ⟨D.entry x, by
    refine ⟨?_, D.crossed x⟩
    intro g
    filter_upwards [h g x.val] with k hk
    apply D.inj
    rw [D.entry_spec, D.entry_spec, hk]⟩

/-- The extension class is independent of the selected section. -/
theorem connecting_eq (D : Extension H (ZMod (2^a)) (factor H w a))
    (h : ∀ (g : H) x, ∀ᶠ k in 𝓝 g, D.act k x = D.act g x)
    (x y : D.Lift) :
    (principal H w a).mkQ (connecting D h x) =
      (principal H w a).mkQ (connecting D h y) := by
  obtain ⟨b,hb⟩ := D.change x y
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨b,?_⟩
  funext g
  change PadicInt.toZModPow a ((chi g.val).val ^ w - 1) * b = D.entry x g - D.entry y g
  rw [hb, map_sub, map_one]
  rfl

/-- Coefficient triangle and the standard finite-coefficient comparison. -/
structure FiniteLevel (H : Subgroup Gamma) (w a : ℕ) (B : Type) [AddCommGroup B] where
  /-- Motivic cohomology with these finite coefficients. -/
  finite : GroupData
  /-- Reduction in the long exact sequence. -/
  reduce : B →+ finite
  /-- Exactness at the preceding integral term. -/
  exact : ∀ x, reduce x = 0 ↔ ∃ y, x = ((2 : ℤ) ^ a) • y
  /-- Finite-coefficient comparison in the degree-one range. -/
  compare : finite ≃+ First H w a

/-- Derive the finite comparison in the larger cochain quotient. -/
def FiniteLevel.comparison {B : Type} [AddCommGroup B] (D : FiniteLevel H w a B) :
    FiniteComparison H w a B where
  finite := D.finite
  reduce := D.reduce
  exact := D.exact
  realize := (forget H w a).toAddMonoidHom.comp D.compare.toAddMonoidHom
  faithful _ := forget_injective.comp D.compare.injective


end OddZeta.V3.Character.Motivic

#lint+ docBlameThm
