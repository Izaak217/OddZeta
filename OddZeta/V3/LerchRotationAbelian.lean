module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchRotationMonomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Prime radicals and the abelian part of the Galois action · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Rotation

open Finset
open scoped Classical

open ZMod Ordinary


variable {I : Type} [Fintype I] {p : I → Nat.Primes} {N : ℕ} [NeZero N] {z : AlgNumbers}

/-- Elements on which the commutator subgroup acts trivially. -/
def Abelian (z : AlgNumbers) : Prop :=
  ∀ σ τ : Gamma, (σ * τ * (τ * σ)⁻¹) z = z

/-- Fixing all abelian elements at once. -/
def FixAbelian (g : Gamma) : Prop := ∀ z : AlgNumbers, Abelian z → g z = z

/-- At a fixed torsion level, every automorphism acts through a single power. -/
theorem power_action (σ : Gamma) (N : ℕ) [NeZero N] :
    ∃ a : ℕ, ∀ z : AlgNumbers, z ^ N = 1 → σ z = z ^ a := by
  obtain ⟨a,ha⟩ := exponent σ N
  refine ⟨a,fun z hz ↦ ?_⟩
  obtain ⟨i,rfl⟩ := ph_exists hz
  exact ha i

/-- All roots of unity belong to the abelian part. -/
theorem abelian_root (hz : z ^ N = 1) : Abelian z := by
  intro σ τ
  obtain ⟨a,ha⟩ := power_action σ N
  obtain ⟨b,hb⟩ := power_action τ N
  let w := (τ * σ)⁻¹ z
  have hw : w ^ N = 1 := by unfold w; rw [← map_pow,hz,map_one]
  have ht : (σ * τ) w = (τ * σ) w := by
    rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,hb w hw,ha w hw,
      map_pow,map_pow,ha w hw,hb w hw,← pow_mul,← pow_mul,Nat.mul_comm]
  rw [AlgEquiv.mul_apply]
  change (σ * τ) w = _
  rw [ht]
  exact (τ * σ).apply_symm_apply _

/-- The radial arguments are nonzero. -/
theorem rad_nonzero (q : Nat.Primes) (N : ℕ) [NeZero N] : rad q.val N ≠ 0 :=
  fun h ↦ radial_ne_zero q.property.one_lt N (congrArg Subtype.val h)

/-- The coordinates of an ordinary Galois translate relative to the original real
radicals at a fixed common level. -/
def Translate (p : I → Nat.Primes) (σ : Gamma) (x : I → ZMod N) : Prop :=
  ∀ i, σ (rad (p i).val N) = ph (x i) * rad (p i).val N

omit [Fintype I] in
/-- Every translate has coordinates, without restricting the cyclotomic action. -/
theorem translated (p : I → Nat.Primes) (σ : Gamma) (N : ℕ) [NeZero N] :
    ∃ x : I → ZMod N, Translate p σ x := by
  have h (i : I) : (σ (rad (p i).val N) / rad (p i).val N) ^ N = 1 := by
    have h₀ : rad (p i).val N ^ N = ((p i).val : AlgNumbers)⁻¹ := Subtype.ext (radial_pow _ _)
    rw [div_pow,← map_pow,h₀,map_inv₀,map_natCast,
      div_self (inv_ne_zero (Nat.cast_ne_zero.mpr (p i).property.ne_zero))]
  choose x hx using fun i ↦ ph_exists (h i)
  exact ⟨x,fun i ↦ by rw [hx,div_mul_cancel₀ _ (rad_nonzero (p i) N)]⟩

/-- Annihilating every Galois translate makes the corresponding monomial
rational, and therefore forces the entire exponent list to vanish. -/
theorem separates (hp : Function.Injective p) (a : I → ZMod N)
    (h : ∀ (σ : Gamma) (x : I → ZMod N), Translate p σ x →
      (∏ i, stdAddChar (x i) ^ (a i).val) = 1) : a = 0 := by
  apply fixed_monomial hp
  intro σ
  obtain ⟨x,hx⟩ := translated p σ N
  have he : (∏ i, ph (x i) ^ (a i).val) = 1 := by
    apply (algebraMap AlgNumbers ℂ).injective
    rw [map_prod,map_one]
    simp only [map_pow]
    exact h σ x hx
  rw [map_prod]
  simp only [map_pow, hx _,mul_pow,prod_mul_distrib,he,one_mul]

end OddZeta.V3.Lerch.Rotation
end

#lint+ docBlameThm
