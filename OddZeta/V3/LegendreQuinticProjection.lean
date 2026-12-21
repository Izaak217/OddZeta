module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreLogBridgeOld
public import Mathlib.FieldTheory.AbelRuffini
import Mathlib.RingTheory.Flat.Domain

/-! # OddZeta.V3.LegendreQuinticProjection · v3.0.4

Project the multiplicative argument group onto its quotient by the
radical arguments, then extend scalars to the algebraic numbers.
All three kinds of earlier rows vanish. An argument with no nonzero
integral power in the radical field survives this projection.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.LogBridge

open Lerch
open scoped Classical TensorProduct

local notation "R" => solvableByRad ℚ ℂ

/-- The underlying nonzero complex number of a formal argument. -/
def argumentValue (x : Arguments) : ℂ := algebraMap AlgNumbers ℂ x.toMul.val

/-- Integer multiples correspond to integer powers in the argument group. -/
theorem argumentValue_zsmul (n : ℤ) (x : Arguments) :
    argumentValue (n • x) = argumentValue x ^ n := by
  rw [argumentValue, argumentValue, toMul_zsmul, Units.val_zpow_eq_zpow_val, map_zpow₀]

/-- Algebraic units whose complex values belong to the radical field. -/
def radicalArguments : Submodule ℤ Arguments where
  carrier := {x | argumentValue x ∈ R}
  zero_mem' := by
    change algebraMap AlgNumbers ℂ 1 ∈ R
    rw [map_one]
    exact one_mem _
  add_mem' {x y} hx hy := by
    change algebraMap AlgNumbers ℂ (x.toMul.val * y.toMul.val) ∈ R
    rw [map_mul]
    exact mul_mem hx hy
  smul_mem' n x hx := by
    change argumentValue (n • x) ∈ R
    rw [argumentValue_zsmul]
    exact (solvableByRad ℚ ℂ).toSubfield.zpow_mem hx n

/-- Quotient the argument factor, keeping the full algebraic scalar field. -/
def radicalProjection : V →ₗ[AlgNumbers] AlgNumbers ⊗[ℤ] (Arguments ⧸ radicalArguments) :=
  radicalArguments.mkQ.baseChange AlgNumbers

/-- Pure tensors over radical arguments vanish. -/
theorem radicalProjection_zero (x : Arguments) (hx : argumentValue x ∈ R) :
    radicalProjection ((1:AlgNumbers) ⊗ₜ[ℤ] x) = 0 := by
  have he : radicalArguments.mkQ x = 0 :=
    (Submodule.Quotient.mk_eq_zero radicalArguments).mpr hx
  rw [radicalProjection, LinearMap.baseChange_tmul, he, TensorProduct.tmul_zero]

/-- A singleton with no nonzero annihilating integer stays independent
after tensoring with the singleton consisting of the scalar one. -/
theorem radicalProjection_ne (x : Arguments)
    (hx : ∀ n : ℤ, n ≠ 0 → argumentValue x ^ n ∉ R) :
    radicalProjection ((1:AlgNumbers) ⊗ₜ[ℤ] x) ≠ 0 := by
  have hu : LinearIndependent ℤ (fun _ : Unit ↦ radicalArguments.mkQ x) := by
    apply LinearIndependent.of_subsingleton' ()
    intro n h
    by_contra hn
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
    apply hx n hn
    rw [← argumentValue_zsmul]
    exact h
  have h₁ : LinearIndependent ℤ (fun _ : Unit ↦ (1:AlgNumbers)) :=
    LinearIndependent.of_subsingleton () one_ne_zero
  exact (h₁.tmul_of_isDomain hu).ne_zero ((), ())

/-- The zero extension of the bracket also maps to zero for a radical
argument, including the value zero. -/
theorem radicalProjection_bracket_zero {x : ℂ} (hx : x ∈ R) :
    radicalProjection (bracket x) = 0 := by
  rw [bracket]
  split
  · exact radicalProjection_zero _ hx
  · exact map_zero _

/-- A genuine algebraic bracket survives whenever the argument has no
nonzero integer power in the radical field. -/
theorem radicalProjection_bracket_ne {x : ℂ} (ha : x ∈ AlgNumbers)
    (hx : ∀ n : ℤ, n ≠ 0 → x^n ∉ R) : radicalProjection (bracket x) ≠ 0 := by
  have hn : x ≠ 0 := by
    rintro rfl
    exact hx 1 one_ne_zero (by simp)
  rw [bracket, dite_eq_left ⟨ha, hn⟩]
  exact radicalProjection_ne _ hx

/-- Every additive character value lies in the radical field. -/
theorem phase_radical {N : ℕ} [NeZero N] (a : ZMod N) :
    ZMod.stdAddChar a ∈ R := by
  apply solvableByRad.rad_mem (NeZero.ne N)
  rw [phase_pow_period]
  exact one_mem _

/-- The character-unit rows use squared moduli of cyclotomic differences. -/
theorem modulus_radical {N : ℕ} [NeZero N] (a : ZMod N) :
    (Character.Kummer.modulus a : ℂ) ∈ R := by
  change algebraMap AlgNumbers ℂ (Character.Kummer.modulus a) ∈ R
  rw [Character.Kummer.modulus_eq, map_sub, map_sub, map_ofNat]
  exact sub_mem (sub_mem (by simp) (phase_radical a)) (phase_radical (-a))

/-- Raising a damped phase to its level leaves an inverse prime times
a root of unity. This works for every allowed damping level. -/
theorem damped_radical (i : Lerch.Index) (a : i.Phases) : i.radical a ∈ R := by
  apply solvableByRad.rad_mem (NeZero.ne i.level)
  rw [Index.radical, mul_pow, radial_pow, phaseRoot_pow]
  exact mul_mem (inv_mem (natCast_mem _ _)) (phase_radical _)

/-- Each entire old observation is killed by the projection, with its
actual character or Fourier coefficients. -/
theorem radicalProjection_old (i : Earlier) : radicalProjection (oldClass i) = 0 := by
  rcases i with p | i | i
  · exact radicalProjection_bracket_zero (natCast_mem _ p.val)
  · change radicalProjection (unitClass i) = 0
    rw [unitClass, map_sum]
    apply Finset.sum_eq_zero
    intro a _
    rw [map_smul, radicalProjection_bracket_zero (modulus_radical a.val), smul_zero]
  · change radicalProjection (dampedClass i) = 0
    rw [dampedClass, map_sum]
    apply Finset.sum_eq_zero
    intro a _
    rw [map_smul, map_neg, radicalProjection_bracket_zero
      (sub_mem (one_mem _) (damped_radical i.val a)), neg_zero, smul_zero]

/-- The full old subspace, without any level restriction, lies in the kernel. -/
theorem prior_le_radical_kernel : prior ≤ LinearMap.ker radicalProjection := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact radicalProjection_old i

/-- Any algebraic argument with the indicated power exclusion contributes
a class outside the actual old span. -/
theorem bracket_not_prior_of_powers {x : ℂ} (ha : x ∈ AlgNumbers)
    (hx : ∀ n : ℤ, n ≠ 0 → x^n ∉ R) : bracket x ∉ prior :=
  fun h ↦ radicalProjection_bracket_ne ha hx (prior_le_radical_kernel h)

end OddZeta.V3.Legendre.LogBridge

#lint+ docBlameThm
