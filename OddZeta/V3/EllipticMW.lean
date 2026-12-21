module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterReduction
public import OddZeta.V3.EllipticSah
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Mordell–Weil coordinates and dyadic separation · v3.0.0

An independent family of points in a finitely generated abelian group
stays independent on integer-valued coordinates, including after
extension to the dyadic field. If the combination with coefficients
reduced at every level is divisible in the group at that level, all
dyadic coefficients are zero. Torsion in the group is allowed.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Elliptic

open Finset

variable {J B : Type} [Fintype J] [AddCommGroup B] [Module.Finite ℤ B]

omit [Module.Finite ℤ B] in
/-- Independence modulo torsion is equivalent to integral independence. -/
theorem independent_iff_mod_torsion (p : J → B) :
    LinearIndependent ℤ p ↔ ∀ c : J → ℤ,
      ∑ j, c j • p j ∈ Submodule.torsion ℤ B → c = 0 := by
  constructor
  · intro hp c hc
    obtain ⟨a,ha⟩ := (Submodule.mem_torsion_iff _).mp hc
    rw [Submonoid.smul_def, Finset.smul_sum] at ha
    simp only [← mul_smul] at ha
    funext j
    exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hp
      (fun k => a.val * c k) ha j)).resolve_left (nonZeroDivisors.coe_ne_zero a)
  · intro h
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    have ht : ∑ k, c k • p k ∈ Submodule.torsion ℤ B := by
      rw [hc]
      exact Submodule.zero_mem _
    exact congrFun (h c ht) j

/-- All integer-valued coordinates separate an independent list, on
passing to rational coefficients. -/
theorem independent_coordinates {p : J → B} (hp : LinearIndependent ℤ p) :
    LinearIndependent ℚ (fun j (L : B →ₗ[ℤ] ℤ) => (L (p j) : ℚ)) := by
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  have ht : ∑ k, c k • p k ∈ Submodule.torsion ℤ B := by
    by_contra hn
    obtain ⟨L,hL⟩ := IntegralExtension.detecting_coordinate hn
    apply hL
    apply Int.cast_injective (α := ℚ)
    let E : ((B →ₗ[ℤ] ℤ) → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj L
    have he := congrArg E hc
    simp only [map_sum, map_zsmul, map_zero] at he
    simp only [zsmul_eq_mul, E, LinearMap.proj_apply] at he
    simpa only [map_sum, map_smul, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_zero] using he
  exact congrFun ((independent_iff_mod_torsion p).mp hp c ht) j

/-- Dyadic coefficients in a relation detected by all coordinates are zero. -/
theorem coordinates_zero {p : J → B} (hp : LinearIndependent ℤ p)
    (b : J → ℚ_[2]) (h : ∀ L : B →ₗ[ℤ] ℤ, ∑ j, b j * (L (p j) : ℚ_[2]) = 0) :
    b = 0 := by
  funext i
  change b i = 0
  by_contra hi
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_ne_zero ℚ hi
  apply hφ
  refine Fintype.linearIndependent_iff.mp (independent_coordinates hp) (fun j => φ (b j)) ?_ i
  funext L
  let E : ((B →ₗ[ℤ] ℤ) → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj L
  change E (∑ j, φ (b j) • (fun L : B →ₗ[ℤ] ℤ => (L (p j) : ℚ))) = 0
  rw [map_sum]
  have he := h L
  have hm (j : J) : b j * (L (p j) : ℚ_[2]) = (L (p j) : ℚ) • b j := by
    rw [Rat.smul_def, Rat.cast_intCast, mul_comm]
  simp_rw [hm] at he
  simpa only [map_sum, map_smul, smul_eq_mul, mul_comm, map_zero, E, LinearMap.proj_apply] using congrArg φ he

/-- The representative of a dyadic scalar at a finite level. -/
def residue (a : ℕ) (d : ℤ_[2]) : ℕ := (PadicInt.toZModPow a d).val

omit [Module.Finite ℤ B] in
/-- Finite divisibility forces each integer coordinate to vanish in the limit. -/
theorem coordinate_limit (p : J → B) (d : J → ℤ_[2])
    (h : ∀ a : ℕ, ∃ y : B, ∑ j, residue a (d j) • p j = (2^a : ℕ) • y)
    (L : B →ₗ[ℤ] ℤ) : ∑ j, (d j : ℚ_[2]) * (L (p j) : ℚ_[2]) = 0 := by
  have hz : ∑ j, d j * (L (p j) : ℤ_[2]) = 0 := by
    apply PadicInt.ext_of_toZModPow.mp
    intro a
    obtain ⟨y,hy⟩ := h a
    have he := congrArg L hy
    simp only [map_sum, map_nsmul, nsmul_eq_mul] at he
    have he' := congrArg (fun x : ℤ => (x : ZMod (2 ^ a))) he
    simp only [residue, Int.cast_mul, Int.cast_sum, Int.cast_natCast,
      ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul] at he'
    simpa only [map_sum, map_mul, map_intCast, map_zero] using he'
  simpa only [PadicInt.coe_sum, PadicInt.coe_mul, PadicInt.coe_intCast,
    PadicInt.coe_zero] using congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) hz

/-- The finite-level argument for an independent family of points. -/
theorem divisible_zero {p : J → B} (hp : LinearIndependent ℤ p) (d : J → ℤ_[2])
    (h : ∀ a : ℕ, ∃ y : B, ∑ j, residue a (d j) • p j = (2^a : ℕ) • y) :
    d = 0 := by
  have hz := coordinates_zero hp (fun j => (d j : ℚ_[2])) (coordinate_limit p d h)
  funext j
  exact PadicInt.ext (congrFun hz j)

end OddZeta.V3.Elliptic

#lint+ docBlameThm
