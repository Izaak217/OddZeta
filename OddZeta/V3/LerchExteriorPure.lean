module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchExteriorCircular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pure weight-two extensions from a cyclotomic regulator bound · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Alternating

open Finset
open scoped Classical

open Primitive Symbols
open scoped TensorProduct


open Character.Distribution

variable {M : Type} [AddCommGroup M] [Module ℚ M] {p : M →ₗ[ℚ] ℂ}

/-- Pure marked extension data. The extra rational dimension is the
freedom in the choice of a Betti lift, retained as a separate class.
The comparison at a root is allowed an independent rational Tate shift
at every embedding. No spanning or period independence is assumed. -/
structure Pure (p : M →ₗ[ℚ] ℂ) where
  /-- Common cyclotomic level containing all the arguments. -/
  m : ℕ
  /-- Reduction and unit groups are formed at a positive level. -/
  [ne : NeZero m]
  /-- Enlarge the common level if necessary. -/
  large : 2 < m
  /-- The pure marked space is finite dimensional. -/
  [finite : FiniteDimensional ℚ M]
  /-- Borel's upper bound for the pure space plus one Betti lift. -/
  bound : Module.finrank ℚ M ≤ m.totient / 2 + 1
  /-- The line of rational shears. -/
  shear : M
  /-- The usual root objects with a fixed lift for each representative. -/
  root : Half m → M
  /-- Comparison at all embeddings of the common field. -/
  read : (ZMod m)ˣ → M →ₗ[ℚ] ℂ
  /-- The marked embedding is the identity. -/
  identity : read 1 = p
  /-- The shift carries its exact Tate period at every embedding. -/
  shift : ∀ b, read b shear = tau ^ 2
  /-- The standard circular comparison, specified only modulo rational
  Tate shifts. -/
  circular : ∀ a b, ∃ q : ℚ, read b (root a) =
    circularTwo ((rep a).val * b.val) + q • tau ^ 2

attribute [instance] Pure.ne

namespace Pure

variable (S : Pure p)

/-- The Hodge regulator at one embedding, normalized by the Tate period. -/
def regulator (b : (ZMod S.m)ˣ) : M →ₗ[ℚ] ℝ :=
  (Complex.imLm.restrictScalars ℚ).comp ((tau ^ 2)⁻¹ • S.read b)

/-- Rational Tate shears disappear in the regulator. -/
theorem regulator_shear (b : (ZMod S.m)ˣ) : S.regulator b S.shear = 0 := by
  change ((tau ^ 2)⁻¹ * S.read b S.shear).im = 0
  rw [S.shift,inv_mul_cancel₀ (pow_ne_zero 2 tau_ne),Complex.one_im]

/-- The regulator values are the actual normalized imaginary parts. -/
theorem regulator_root (a : Half S.m) (b : (ZMod S.m)ˣ) :
    S.regulator b (S.root a) = realRow 2 (rep a) b := by
  obtain ⟨q,hq⟩ := S.circular a b
  change ((tau ^ 2)⁻¹ * S.read b (S.root a)).im = _
  rw [hq,Rat.smul_def,mul_add,← mul_assoc,mul_right_comm _ (q : ℂ),
    inv_mul_cancel₀ (pow_ne_zero 2 tau_ne),one_mul,Complex.add_im,Complex.ratCast_im,add_zero,
    mul_comm,← div_eq_mul_inv]
  rfl

/-- A proposed basis in the marked pure space. -/
def vectors : Option (Half S.m) → M
  | none => S.shear
  | some a => S.root a

/-- The regulator separates the root objects and the marked comparison
then separates the remaining rational shear. -/
theorem independent : LinearIndependent ℚ S.vectors := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  rw [Fintype.sum_option] at hc
  have he : ∑ a : Half S.m, (c (some a) : ℝ) • realRow 2 (rep a) = 0 := by
    funext b
    have ht := congrArg (S.regulator b) hc
    simp only [map_add,map_sum,map_smul,vectors,S.regulator_shear,S.regulator_root,
      smul_zero,zero_add,map_zero,Rat.smul_def] at ht
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using ht
  have hz (a : Half S.m) : c (some a) = 0 := Rat.cast_eq_zero.mp
    (Fintype.linearIndependent_iff.mp (realRow_independent (by decide : 1 < 2)) _ he a)
  have hn : S.shear ≠ 0 := by
    intro hs
    have ht := S.shift 1
    rw [hs,map_zero] at ht
    exact pow_ne_zero 2 tau_ne ht.symm
  simp only [hz,zero_smul,sum_const_zero,add_zero,vectors] at hc
  rintro (_|a)
  · exact (smul_eq_zero.mp hc).resolve_right hn
  · exact hz a

/-- The conjecture-free upper rank input and the analytic lower rank
give all the marked pure generators. -/
theorem spans : Submodule.span ℚ (Set.range S.vectors) = ⊤ := by
  have := S.finite
  have : Fact (2 < S.m) := ⟨S.large⟩
  have hc := half_card (ZMod.neg_one_ne_one (n := S.m))
  apply S.independent.span_eq_top_of_card_eq_finrank'
  refine le_antisymm S.independent.fintype_card_le_finrank ?_
  rw [Fintype.card_option]
  have hb := S.bound
  omega

end Pure

end OddZeta.V3.Lerch.Alternating
end

#lint+ docBlameThm
