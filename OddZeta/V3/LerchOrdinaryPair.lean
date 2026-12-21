module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchOrdinaryArch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two distinct real logarithm tests at each frequency · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset
open scoped Classical


namespace Ordinary

variable {V P : Type} [AddCommGroup V] [Module ℂ V] {D : Places V P}
    {N e : ℕ} [NeZero N]

/-- A positive ratio and a negative ratio cannot specify the same complex scalar.
This is the two by two determinant used at a paired frequency. -/
theorem opposite_ratios (a : ℂ) {u v w z : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hz : 0 < z)
    (h : a * u = v) (h' : a * w = -(z : ℂ)) : False := by
  have he : (v : ℂ) * w = -(z : ℂ) * u := by
    rw [← h, ← h', mul_right_comm]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    Complex.ofReal_inj] at he
  exact (ne_of_gt (lt_trans (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hz) hu)
    (mul_pos hv hw))) he

/-- The two elementary classes at h and h + e are linearly independent. This
requires no hypothesis of logarithm independence and includes the case p ∣ e. -/
theorem Archimedean.independent (H : Archimedean D) (q : Nat.Primes)
    (hN : N = 2 * e) (h : ℕ) :
    LinearIndependent ℂ ![circle D.v q.val N h, circle D.v q.val N (h + e)] := by
  obtain ⟨L, R, d, δ, hz, he, ht⟩ := H.pair q hN
  obtain ⟨u, hu, hu'⟩ := positive_logSum q.property.one_lt N (h + e)
  obtain ⟨v, hv, hv'⟩ := positive_logSum q.property.one_lt N h
  obtain ⟨w, hw, hw'⟩ := positive_logSum q.property.one_lt N (d * (h + e))
  obtain ⟨z, hzp, hz'⟩ := positive_logSum q.property.one_lt N (d * h)
  rw [linearIndependent_fin2]
  constructor
  · intro h0
    change circle D.v q.val N (h + e) = 0 at h0
    have hl := (ht (h + e)).1
    rw [h0, map_zero, hu'] at hl
    exact Complex.ofReal_ne_zero.mpr hu.ne' hl.symm
  · intro a ha
    change a • circle D.v q.val N (h + e) = circle D.v q.val N h at ha
    have hl := congrArg L ha
    have hr := congrArg R ha
    rw [map_smul, smul_eq_mul, (ht _).1, (ht _).1, hu', hv'] at hl
    rw [map_smul, smul_eq_mul, (ht _).2, (ht _).2, hw', hz', pow_add, he,
      mul_neg_one, neg_mul, mul_neg, mul_left_comm] at hr
    exact opposite_ratios a hu hv hw hzp hl (mul_left_cancel₀ (pow_ne_zero h hz)
      (by rw [mul_neg]; exact neg_eq_iff_eq_neg.mp hr))

/-- The rotation multiplier has exact period e independently of the shift. -/
theorem rotation_pow (hN : N = 2 * e) (n : ℕ) :
    ZMod.stdAddChar (2 : ZMod N) ^ n = 1 ↔ e ∣ n := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
    ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := N)),
    ZMod.injective_stdAddChar.eq_iff, ← Nat.cast_two, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff, Nat.mul_comm _ 2, hN,
    Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]

/-- Comparison of two equal Fourier coordinates gives the divisibility needed
to locate the two possible positive representatives. -/
theorem rotation_dvd (hN : N = 2 * e) {a b : ℕ} (hle : a ≤ b)
    (he : ZMod.stdAddChar (2 : ZMod N) ^ a = ZMod.stdAddChar (2 : ZMod N) ^ b) :
    e ∣ b - a := by
  have hz : ZMod.stdAddChar (2 : ZMod N) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [phase_norm]; exact one_ne_zero)
  apply (rotation_pow hN _).mp
  apply mul_right_cancel₀ (pow_ne_zero a hz)
  rw [← pow_add, Nat.sub_add_cancel hle, one_mul, he]

/-- Given the frequency with representative s ∈ [1,e], the full list of positive
representatives on the doubled circle is s and s + e. -/
theorem pair_cases (hN : N = 2 * e) {s h : ℕ} (hs : 0 < s) (hs' : s ≤ e)
    (hh : 0 < h) (hh' : h ≤ N)
    (he : ZMod.stdAddChar (2 : ZMod N) ^ s = ZMod.stdAddChar (2 : ZMod N) ^ h) :
    h = s ∨ h = s + e := by
  have hle : s ≤ h := by
    by_contra! hlt
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) (rotation_dvd hN hlt.le he.symm)
    omega
  obtain ⟨a, ha⟩ := rotation_dvd hN hle he
  have h2 : a < 2 := by
    by_contra! h2
    have := Nat.mul_le_mul_left e h2
    omega
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
  · rw [Nat.mul_zero] at ha
    omega
  · rw [Nat.mul_one] at ha
    omega

/-- The standard positive representative for a displayed frequency can always
be chosen in the lower half. -/
theorem representative (hN : N = 2 * e) {h : ℕ} (hh : 0 < h) (hh' : h ≤ N) :
    ∃ s : ℕ, 0 < s ∧ s ≤ e ∧
      ZMod.stdAddChar (2 : ZMod N) ^ s = ZMod.stdAddChar (2 : ZMod N) ^ h := by
  by_cases he : h ≤ e
  · exact ⟨h, hh, he, rfl⟩
  · refine ⟨h - e, by omega, by omega, ?_⟩
    calc
      _ = ZMod.stdAddChar (2 : ZMod N) ^ (h - e + e) := by
        rw [pow_add, (rotation_pow hN _).mpr (dvd_refl _), mul_one]
      _ = _ := by rw [Nat.sub_add_cancel (le_of_not_ge he)]

end Ordinary

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
