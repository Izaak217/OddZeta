module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveChart
public import OddZeta.V3.LerchPrimitiveQuadratic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Signed conjugate differences in residue coordinates · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


open Ordinary

variable {q : Nat.Primes} {e L Q d : ℕ} [NeZero e] [NeZero Q] [NeZero L] {n : Bool}

/-- Congruences needed for a signed phase symmetry. -/
def Transport (p e L d : ℕ) (n : Bool) : Prop :=
  e % 2 = 1 ∧ L % 2 = 0 ∧ 0 < level p ∧
    d.Coprime (e * L * level p) ∧ (d : ZMod e) = 1 ∧ Pattern p d n

/-- The congruences and the quadratic sign can be checked by finite arithmetic. -/
instance (p e L d : ℕ) (n : Bool) : Decidable (Transport p e L d n) := by
  unfold Transport
  infer_instance

omit [NeZero e] in
/-- The square-root sign is independent of a choice of algebraic square root. -/
theorem sign_rad (a y : AlgNumbers) (σ : Gamma)
    (hr : a ^ (2 * e) = (q.val : AlgNumbers)⁻¹)
    (hy : y ^ 2 = q.val) (hs : σ y = sign n * y) :
    σ a ^ e = a ^ e * sign n := by
  have hq : (q.val : AlgNumbers) ≠ 0 := Nat.cast_ne_zero.mpr q.property.ne_zero
  have hne : y ≠ 0 := fun h => by rw [h, zero_pow (by decide : 2 ≠ 0)] at hy; exact hq hy.symm
  have h : (a ^ e * y) ^ 2 = 1 := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm, hr, hy, inv_mul_cancel₀ hq]
  have he : σ (a ^ e * y) = a ^ e * y := by
    rcases sq_eq_one_iff.mp h with h | h <;> simp only [h, map_neg, map_one]
  rw [map_mul, map_pow, hs, ← mul_assoc] at he
  have hu : sign n * sign n = 1 := by cases n <;> simp [sign]
  rw [← mul_right_cancel₀ hne he, mul_assoc, hu, mul_one]

omit [NeZero L] in
/-- A simultaneous sign and unit action on the level of a chart. -/
theorem Transport.signed (h : Transport q.val e L d n) (hQ : Q = e * L) :
    ∃ (u : (ZMod Q)ˣ) (b : ZMod Q), u.val = d ∧ ph b = sign n ∧ Signed q e u b := by
  obtain ⟨he, hL, hl, hc, _, hp⟩ := h
  rw [← hQ] at hc
  have : NeZero (level q.val) := ⟨hl.ne'⟩
  obtain ⟨σ,hσ⟩ := exists_multiplier hc
  obtain ⟨y, hy, hs⟩ := hp.trace hσ (dvd_mul_left _ _)
  have hQe : Even Q := by rw [hQ]; exact (Nat.even_iff.mpr hL).mul_left _
  have hse : sign n ^ e = sign n := by
    cases n
    · exact one_pow e
    · exact (Nat.odd_iff.mpr he).neg_one_pow
  have hsQ : sign n ^ Q = 1 := by
    cases n
    · exact one_pow Q
    · exact hQe.neg_one_pow
  obtain ⟨b,hb⟩ := ph_exists hsQ
  have hu := (ZMod.isUnit_iff_coprime d Q).mpr (hc.of_dvd_right (dvd_mul_right _ _))
  refine ⟨hu.unit, b, rfl, hb, σ, hσ Q (dvd_mul_right _ _), ?_⟩
  rw [mul_pow, hb, hse]
  exact sign_rad _ _ σ (Subtype.ext (radial_pow _ _)) hy hs

/-- Scalar sign in the Fourier coefficient field. -/
def scalar (n : Bool) : ℂ := (sign n : ℂ)

namespace Chart.Solution

variable {C : Chart e L Q} (S : C.Solution q)

omit [NeZero L] in
/-- A signed phase action gives a new homogeneous relation on precisely
the difference of the transformed and original residue coordinates. -/
theorem difference (h : Transport q.val e L d n) :
    ∃ S' : C.Solution q, ∀ r : ZMod L, S'.V r = S.V r - scalar n ^ r.val * S.V (r * (d : ZMod L)) := by
  obtain ⟨u,b,hu,hb,hs⟩ := h.signed C.full
  have hd : (d : ZMod e) = 1 := h.2.2.2.2.1
  have hL : (L : ZMod Q) * u.val = L := by
    apply C.ext
    · rw [map_mul,hu,map_natCast,map_natCast,hd,mul_one]
    · rw [map_mul,map_natCast,ZMod.natCast_self,zero_mul]
  refine ⟨⟨_, S.eigen.sub (S.eigen.moved u b hL), S.kernel.sub
    (S.kernel.moved C.full S.eigen u b hs)⟩, fun r => ?_⟩
  have hv : u.val * C.lift r = C.lift (r * (d : ZMod L)) := by
    apply C.ext
    · rw [map_mul,hu,map_natCast,hd,one_mul,C.first_lift,C.first_lift]
    · rw [map_mul,hu,map_natCast,C.last_lift,C.last_lift,mul_comm]
  have hl : scalar n ^ L = 1 := by
    have hh : Even L := Nat.even_iff.mpr h.2.1
    cases n
    · exact one_pow L
    · exact hh.neg_one_pow
  have hm : (C.lift r).val % L = r.val := by
    rw [← ZMod.val_natCast, ← map_natCast C.last, ZMod.natCast_zmod_val, C.last_lift]
  have ha : scalar n ^ (C.lift r).val = scalar n ^ r.val := by
    conv_lhs => rw [← Nat.mod_add_div (C.lift r).val L, pow_add, pow_mul, hl, one_pow, mul_one, hm]
  change W (S.w - moved S.w u b) (C.lift r) = _
  rw [W_sub, W_moved, hv, show stdAddChar b = scalar n from congrArg Subtype.val hb, ha]
  rfl

/-- Agreement on the residues that can attain a maximum suffices to
obtain agreement everywhere. -/
theorem symmetry (h : Transport q.val e L d n)
    (large_fixed : ∀ r : ZMod L, 8 * e < 25 * r.val.gcd L →
      (3 ≤ q.val → 3 * e < 8 * r.val.gcd L) →
      scalar n ^ r.val = 1 ∧ r * (d : ZMod L) = r)
    (r : ZMod L) : S.V r = scalar n ^ r.val * S.V (r * (d : ZMod L)) := by
  obtain ⟨S',hv⟩ := S.difference h
  have hw : S'.w = 0 := by
    by_contra hn
    obtain ⟨v,hv',h₁,h₂⟩ := S'.large hn
    obtain ⟨ha,hb⟩ := large_fixed v h₁ h₂
    exact hv' (by rw [hv, ha, hb, one_mul, sub_self])
  apply sub_eq_zero.mp
  rw [← hv r, V, hw]
  simp [W]

end Chart.Solution

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
