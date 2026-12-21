module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchAbelianTransport
public import OddZeta.V3.LerchAbelianGlobalSigns
public import OddZeta.V3.LerchBoundaryConjugates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Galois transport on the canonical tensor and its finite places · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Abelian

open Finset
open scoped Classical

open Primitive


open Ordinary Rotation
open scoped TensorProduct

/-- The canonical linear valuation is the specified rational order on numbers. -/
theorem canonical_value (r : Place) (x : AlgNumbers) (hx : x ≠ 0) :
    canonical.valuation r (canonical.v x) = (r.ord x : ℂ) :=
  valuation_apply bracketTensor_universal r hx

/-- The valuation triangle inequality in the actual column convention. -/
theorem canonical_triangle (r : Place) (x : ℂ) (ha : x ∈ AlgNumbers)
    (y : ℂ) (hb : y ∈ AlgNumbers) (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    min (canonical.valuation r (canonical.v x)).re (canonical.valuation r (canonical.v y)).re ≤
      (canonical.valuation r (canonical.v (x-y))).re := by
  let a : AlgNumbers := ⟨x,ha⟩
  let b : AlgNumbers := ⟨y,hb⟩
  have ha' : a ≠ 0 := fun he ↦ hx (congrArg Subtype.val he)
  have hb' : b ≠ 0 := fun he ↦ hy (congrArg Subtype.val he)
  have hab : a ≠ b := fun he ↦ hxy (congrArg Subtype.val he)
  change min (canonical.valuation r (canonical.v a)).re (canonical.valuation r (canonical.v b)).re ≤
    (canonical.valuation r (canonical.v (a-b : AlgNumbers))).re
  rw [canonical_value _ _ ha',canonical_value _ _ hb',canonical_value _ _ (sub_ne_zero.mpr hab),
    Complex.ratCast_re,Complex.ratCast_re,Complex.ratCast_re]
  exact_mod_cast r.ord_triangle ha' hb' hab

/-- Every linear action on the canonical tensor realizing an automorphism
transports all valuations, on arbitrary complex linear combinations. -/
theorem canonical_transport (r : Place) {σ : Gamma} {L : Brackets →ₗ[ℂ] Brackets}
    (h : Realizes canonical σ L) (z : Brackets) :
    canonical.valuation r (L z) = canonical.valuation (r.pull σ) z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul c b =>
    have ht : c ⊗ₜ[ℤ] b = c • canonical.v b.toMul.val := by
      change _ = c • bracketTensor b.toMul.val
      rw [bracketTensor_apply _ b.toMul.ne_zero,
        show Units.mk0 b.toMul.val b.toMul.ne_zero = b.toMul from Units.ext rfl,
        TensorProduct.smul_tmul',smul_eq_mul,mul_one]
      rfl
    rw [ht,map_smul,h _ b.toMul.ne_zero,map_smul,map_smul,
      canonical_value _ _ ((map_ne_zero σ).mpr b.toMul.ne_zero),
      canonical_value _ _ b.toMul.ne_zero,r.ord_pull σ b.toMul.ne_zero]

/-- The algebraic square root in the positive real marking. -/
def sqrtClass (q : Nat.Primes) : AlgNumbers := (rad q.val 2)⁻¹

/-- This notation uses the positive square root. -/
theorem sqrtClass_value (q : Nat.Primes) :
    (sqrtClass q : ℂ) = (Real.sqrt q.val : ℂ) := by
  change (radial q.val 2)⁻¹ = _
  rw [radial_two,inv_inv]

/-- Both complementary factors of the square root are nonzero. -/
theorem sqrtClass_ne (p : Nat.Primes) : sqrtClass p - 1 ≠ 0 ∧ sqrtClass p + 1 ≠ 0 := by
  have hn : sqrtClass p ^ 2 ≠ 1 := by
    rw [show sqrtClass p ^ 2 = p.val from reciprocal_pow p 2]
    exact_mod_cast p.property.ne_one
  exact ⟨fun h ↦ hn (by rw [sub_eq_zero.mp h,one_pow]),
    fun h ↦ hn (by rw [eq_neg_iff_add_eq_zero.mpr h]; norm_num)⟩

end OddZeta.V3.Lerch.Abelian
end

#lint+ docBlameThm
