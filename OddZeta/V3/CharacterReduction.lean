module

import Batteries.Tactic.Lint
public import OddZeta.IntegralExtension
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! # Simultaneous finite-coefficient comparison · v3.0.0

This is the multi-column version of the reduction argument in
`OddZeta.IntegralExtension`. Work in the entire integral source before
its extension of scalars, with a common denominator for the relation
and a second common denominator for the coboundary. Torsion in the
source is allowed.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character

open Finset IntegralExtension

variable {I B : Type} [Fintype I] [AddCommGroup B] {H : Subgroup Gamma} {w : ℕ}

/-- Clear all dyadic coefficients by one fixed power of two. -/
theorem clear_all (c : I → ℚ_[2]) :
    ∃ m : ℕ, ∃ d : I → ℤ_[2], ∀ i, (d i : ℚ_[2]) = 2 ^ m * c i := by
  classical
  choose h u hu using fun i => IntegralExtension.clear (c i)
  let m := ∑ i, h i
  refine ⟨m, fun i => 2 ^ (m - h i) * u i, fun i => ?_⟩
  have hi : h i ≤ m := single_le_sum (fun j _ => Nat.zero_le (h j)) (mem_univ i)
  have h2 : ((2 : ℤ_[2]) : ℚ_[2]) = 2 := by
    simpa only [Nat.cast_ofNat] using (PadicInt.coe_natCast (p := 2) 2)
  rw [PadicInt.coe_mul, PadicInt.coe_pow, h2, hu, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel hi]

/-- Finite-level reduction commutes with the weighted sum. Only the residues
of integral coefficients are used on the integral source. -/
theorem reduction_sum (c : I → B) (z : I → H → ℤ_[2]) (a : ℕ)
    (red : B →+ Classes H w a) (hred : ∀ i, red (c i) = reduced H w a (z i))
    (d : I → ℤ_[2]) :
    red (∑ i, (PadicInt.toZModPow a (d i)).val • c i) =
      reduced H w a (fun g => ∑ i, d i * z i g) := by
  rw [map_sum]
  simp_rw [map_nsmul, hred, reduced, ← map_nsmul]
  rw [← map_sum]
  congr 1
  funext g
  let E : (H → ZMod (2 ^ a)) →ₗ[ZMod (2 ^ a)] ZMod (2 ^ a) := LinearMap.proj g
  change E (∑ i, (PadicInt.toZModPow a (d i)).val •
    (fun g => PadicInt.toZModPow a (z i g))) = _
  rw [map_sum, map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, map_mul]
  rfl

/-- Injectivity of the finite comparison maps annihilates every integral
source coordinate of a split dyadic combination. Both denominators are
cleared before the reduction level is chosen. -/
theorem coordinate_zero (c : I → B) (z : I → H → ℤ_[2])
    (red : ∀ a, B →+ Classes H w a)
    (inj : ∀ a, 0 < a → ∀ x, red a x = 0 → ∃ y, x = ((2 : ℤ) ^ a) • y)
    (rep : ∀ a, 0 < a → ∀ i, red a (c i) = reduced H w a (z i))
    (L : B →+ ℤ) (r : I → ℚ_[2]) (u : ℚ_[2])
    (hu : ∀ g : H, ∑ i, r i * (z i g : ℚ_[2]) =
      (((chi g.val).val : ℚ_[2]) ^ w - 1) * u) :
    ∑ i, r i * (L (c i) : ℚ_[2]) = 0 := by
  obtain ⟨m, d, hd⟩ := clear_all r
  let y := fun g => ∑ i, d i * z i g
  have hy (g : H) : (y g : ℚ_[2]) =
      (((chi g.val).val : ℚ_[2]) ^ w - 1) * (2 ^ m * u) := by
    simp only [y, PadicInt.coe_sum, PadicInt.coe_mul, hd, mul_assoc, ← mul_sum]
    rw [hu, mul_left_comm]
  obtain ⟨h, hz⟩ := IntegralExtension.vanishes y _ hy
  have zero : (2 : ℤ_[2]) ^ h * ∑ i, d i * (L (c i) : ℤ_[2]) = 0 := by
    apply PadicInt.ext_of_toZModPow.mp
    intro a
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have : Subsingleton (ZMod (2 ^ 0)) := by rw [pow_zero]; infer_instance
      exact Subsingleton.elim _ _
    let v := ∑ i, (PadicInt.toZModPow a (d i)).val • c i
    have hv : red a v = reduced H w a y := reduction_sum c z a (red a) (rep a ha) d
    obtain ⟨b, hb⟩ := inj a ha (((2 : ℤ) ^ h) • v) (by rw [map_zsmul, hv, hz])
    have he := congrArg L hb
    simp only [map_zsmul, v, map_sum, map_nsmul, nsmul_eq_mul, zsmul_eq_mul] at he
    have he' := congrArg (fun x : ℤ => (x : ZMod (2 ^ a))) he
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_sum,
      Int.cast_natCast, ZMod.natCast_zmod_val] at he'
    have hzero : (2 : ZMod (2 ^ a)) ^ a = 0 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2 ^ a)
    rw [hzero, zero_mul] at he'
    simpa only [map_mul, map_pow, map_ofNat, map_sum, map_intCast, map_zero] using he'
  have hsum := (mul_eq_zero.mp zero).resolve_left (pow_ne_zero h (by norm_num))
  have ht := congrArg (fun x : ℤ_[2] => (x : ℚ_[2])) hsum
  simp only [PadicInt.coe_sum, PadicInt.coe_mul, hd, PadicInt.coe_intCast, PadicInt.coe_zero,
    mul_assoc, ← mul_sum] at ht
  exact (mul_eq_zero.mp ht).resolve_left (pow_ne_zero m (by norm_num))

/-- A scalar assignment compatible with all finite linear relations extends
to a linear functional on the ambient space. -/
theorem extend_coordinate {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (v : I → V) (a : I → K)
    (h : ∀ c : I → K, ∑ i, c i • v i = 0 → ∑ i, c i * a i = 0) :
    ∃ L : V →ₗ[K] K, ∀ i, L (v i) = a i := by
  classical
  let F := Fintype.linearCombination K v
  let G := Fintype.linearCombination K a
  have hker : F.ker ≤ G.ker := fun c hc => h c hc
  let E := (F.ker.liftQ G hker).comp F.quotKerEquivRange.symm.toLinearMap
  obtain ⟨L, hL⟩ := E.exists_extend
  have hfg (x : I → K) : L (F x) = G x := by
    have he := DFunLike.congr_fun hL (F.quotKerEquivRange (Submodule.Quotient.mk x))
    simpa only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.quotKerEquivRange_apply_mk,
      E, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Submodule.liftQ_apply] using he
  refine ⟨L, fun i => ?_⟩
  simpa only [F, G, Fintype.linearCombination_apply_single, one_smul] using hfg (Pi.single i 1)

/-- Normalize the cohomological convention. Multiplication by the cyclotomic
power converts the upper-right entry into an ordinary twisted cocycle. -/
theorem twist_mul (g : Gamma) (w : ℕ) :
    ((chi g).val : ℚ_[2]) ^ w * tate g ^ w = 1 := by
  have hn : ((chi g).val : ℚ_[2]) ≠ 0 := by
    intro h
    exact (chi g).ne_zero (PadicInt.ext h)
  change ((chi g).val : ℚ_[2]) ^ w * (((chi g).val : ℚ_[2])⁻¹) ^ w = 1
  rw [← mul_pow, mul_inv_cancel₀ hn, one_pow]

/-- A split cohomological pushout stays a coboundary for integral representatives
of any common multiple. Each lift can have its own coboundary correction. -/
theorem twist_relation (b : I → H → ℚ_[2]) (z : I → H → ℤ_[2])
    (scale : ℚ_[2]) (offset : I → ℚ_[2])
    (hz : ∀ i g, (z i g : ℚ_[2]) =
      scale * ((chi g.val).val : ℚ_[2]) ^ w * b i g +
        (((chi g.val).val : ℚ_[2]) ^ w - 1) * offset i)
    (r : I → ℚ_[2]) (u : ℚ_[2])
    (hu : ∀ g, ∑ i, r i * b i g = u - u * tate g.val ^ w)
    (g : H) :
    ∑ i, r i * (z i g : ℚ_[2]) =
      (((chi g.val).val : ℚ_[2]) ^ w - 1) * (scale * u + ∑ i, r i * offset i) := by
  let t := ((chi g.val).val : ℚ_[2]) ^ w
  calc
    _ = scale * t * (∑ i, r i * b i g) + (t - 1) * ∑ i, r i * offset i := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [hz]
      dsimp only [t]
      ring
    _ = _ := by
      rw [hu]
      dsimp only [t]
      linear_combination -scale * u * twist_mul g.val w

/-- The reader is constructed from finite integral maps. It need not be
postulated on the whole dyadic cochain space. -/
theorem finite_reader (c : I → B) (z : I → H → ℤ_[2]) (b : I → H → ℚ_[2])
    (red : ∀ a, B →+ Classes H w a)
    (inj : ∀ a, 0 < a → ∀ x, red a x = 0 → ∃ y, x = ((2 : ℤ) ^ a) • y)
    (rep : ∀ a, 0 < a → ∀ i, red a (c i) = reduced H w a (z i))
    (scale : ℚ_[2]) (offset : I → ℚ_[2])
    (hz : ∀ i g, (z i g : ℚ_[2]) =
      scale * ((chi g.val).val : ℚ_[2]) ^ w * b i g +
        (((chi g.val).val : ℚ_[2]) ^ w - 1) * offset i)
    (L : B →+ ℤ) :
    ∃ E : (H → ℚ_[2]) →ₗ[ℚ_[2]] ℚ_[2],
      (∀ u, E (fun g => u - u * tate g.val ^ w) = 0) ∧
      ∀ i, E (b i) = (L (c i) : ℚ_[2]) := by
  let v : Option I → H → ℚ_[2] := fun i => i.elim (fun g => 1 - tate g.val ^ w) b
  let a : Option I → ℚ_[2] := fun i => i.elim 0 (fun j => L (c j))
  have h (r : Option I → ℚ_[2]) (hr : ∑ i, r i • v i = 0) : ∑ i, r i * a i = 0 := by
    have hu (g : H) : ∑ i, r (some i) * b i g = -r none - -r none * tate g.val ^ w := by
      let P : (H → ℚ_[2]) →ₗ[ℚ_[2]] ℚ_[2] := LinearMap.proj g
      have hp := congrArg P hr
      simp only [map_sum, map_smul, map_add, map_zero, Fintype.sum_option] at hp
      change r none * (1 - tate g.val ^ w) + ∑ i, r (some i) * b i g = 0 at hp
      rw [eq_neg_of_add_eq_zero_right hp]
      ring
    rw [Fintype.sum_option]
    change r none * 0 + ∑ i, r (some i) * (L (c i) : ℚ_[2]) = 0
    rw [mul_zero, zero_add]
    exact coordinate_zero c z red inj rep L (fun i => r (some i)) _
      (twist_relation b z scale offset hz (fun i => r (some i)) (-r none) hu)
  obtain ⟨E, hE⟩ := extend_coordinate v a h
  refine ⟨E, ?_, fun i => hE (some i)⟩
  intro u
  have he : (fun g : H => u - u * tate g.val ^ w) = u • v none := by
    funext g
    change u - u * tate g.val ^ w = u * (1 - tate g.val ^ w)
    ring
  rw [he, map_smul, hE]
  exact mul_zero _

end OddZeta.V3.Character

#lint+ docBlameThm

