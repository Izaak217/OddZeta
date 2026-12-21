module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveFailure
public import OddZeta.V3.LerchPrimitiveLog
public import OddZeta.V3.CharacterEmbeddings
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The archimedean obstruction for every real prime and period · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


open Filter
open scoped Topology

variable {V P : Type} [AddCommGroup V] [Module ℂ V] {J : Finset Index}
    {D : Places V P} {e Q : ℕ} [NeZero e] [NeZero Q]

/-- All conjugates of the positive real radical have the same norm. -/
theorem root_norm (q : Nat.Primes) (e : ℕ) [NeZero e] (t : ℂ)
    (ht : t ^ (2 * e) = (q.val : ℂ)⁻¹) :
    ‖t‖ ^ e = (Real.sqrt q.val)⁻¹ ∧ ‖t‖ < 1 ∧ t ≠ 0 := by
  have hq : 1 < (q.val : ℝ) := by exact_mod_cast q.property.one_lt
  have hs : 1 < Real.sqrt q.val := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hq
  have hnorm : ‖t‖ ^ e = (Real.sqrt q.val)⁻¹ := by
    apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp
    rw [← pow_mul, Nat.mul_comm e 2, ← norm_pow, ht, norm_inv, Complex.norm_natCast,
      inv_pow, Real.sq_sqrt (by positivity)]
  refine ⟨hnorm, ?_, ?_⟩
  · by_contra! h
    exact (not_lt_of_ge (one_le_pow₀ h)) (hnorm.trans_lt (inv_lt_one_of_one_lt₀ hs))
  · intro h
    rw [h, norm_zero, zero_pow (NeZero.ne e)] at hnorm
    exact (inv_pos.mpr (lt_trans zero_lt_one hs)).ne hnorm

/-- Apply the logarithmic functional at a cyclotomic automorphism. Its
sign on the square root need not be known or independently selectable. -/
theorem embedded (H : Ordinary.Archimedean D) (q : Nat.Primes) (w : ZMod Q → ℂ)
    (h : (∑ b, w b • D.v (1 - radial q.val (2 * e) * stdAddChar b)) = 0)
    (u : (ZMod Q)ˣ) :
    ∃ t : ℂ, t ^ (2 * e) = (q.val : ℂ)⁻¹ ∧
      (∑ b, w b * Ordinary.logValue (t * stdAddChar (b * u.val))) = 0 := by
  obtain ⟨g, hg⟩ := Character.Kummer.exists_embedding u
  let a := Ordinary.rad q.val (2 * e)
  have ha : a ^ (2 * e) = (q.val : AlgNumbers)⁻¹ := Subtype.ext (radial_pow _ _)
  have ht : g a ^ (2 * e) = (q.val : AlgNumbers)⁻¹ := by
    rw [← map_pow, ha, map_inv₀, map_natCast]
  obtain ⟨L, hL⟩ := H g
  refine ⟨g a, congrArg Subtype.val ht, ?_⟩
  have hr (b : ZMod Q) : g (Ordinary.ph b) = Ordinary.ph (b * u.val) := by
    rw [hg _ (Ordinary.ph_pow b)]
    apply Subtype.ext
    change stdAddChar b ^ u.val.val = stdAddChar (b * u.val)
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, natCast_zmod_val, mul_comm]
  have htest (b : ZMod Q) : (-L) (D.v (1 - radial q.val (2 * e) * stdAddChar b)) =
      Ordinary.logValue ((g a : ℂ) * stdAddChar (b * u.val)) := by
    have hn : 1 - a * Ordinary.ph b ≠ 0 := by
      intro he
      have hv : 1 - radial q.val (2 * e) * stdAddChar b = 0 := congrArg Subtype.val he
      have hu := congrArg norm (sub_eq_zero.mp hv)
      rw [norm_one, norm_mul, phase_norm, mul_one] at hu
      exact (radial_norm_lt_one q.property.one_lt _).ne' hu
    have hv := hL _ hn
    rw [map_sub, map_one, map_mul, hr] at hv
    exact congrArg Neg.neg hv
  have hsum := congrArg (-L) h
  simp only [map_sum, _root_.map_smul, smul_eq_mul, htest, map_zero] at hsum
  exact hsum

/-- The extracted divisor is automatically coprime to the faithful
rotation period. Even surviving periods therefore lose the full dyadic
part of the candidate divisor. -/
theorem coprime_divisor {M g : ℕ} (hQ : Q = e * M) (χ : AddChar (ZMod e) ℂ)
    (hi : Function.Injective χ) (w : ZMod Q → ℂ)
    (hc : ∀ b, w (b + (M : ZMod Q)) = (χ 1)⁻¹ * w b) (u : (ZMod Q)ˣ)
    (hn : W w (u.val * g) ≠ 0) : g.Coprime e := by
  have he := frequency_character χ w hc hn
  have ha (n : ℕ) (hd : e ∣ n * g) : e ∣ n := by
    have hm : Q ∣ M * (n * g) := by rw [hQ, mul_comm e]; exact Nat.mul_dvd_mul_left M hd
    have hz : ((M * (n * g) : ℕ) : ZMod Q) = 0 := (natCast_eq_zero_iff _ _).mpr hm
    have ht : χ (n : ZMod e) = χ 0 := by
      rw [← Nat.smul_one_eq_cast, AddChar.map_nsmul_eq_pow, ← he,
        ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, show (n : ZMod Q) * (M * (u.val * g)) =
          ((M * (n * g) : ℕ) : ZMod Q) * u.val by push_cast; ring, hz, zero_mul]
      rw [AddChar.map_zero_eq_one, AddChar.map_zero_eq_one]
    exact (natCast_eq_zero_iff _ _).mp (hi ht)
  let d := Nat.gcd g e
  obtain ⟨a, hga⟩ : d ∣ g := Nat.gcd_dvd_left g e
  obtain ⟨b, heb⟩ : d ∣ e := Nat.gcd_dvd_right g e
  have hb := ha b ⟨a, by rw [hga, heb]; ring⟩
  have hp : 0 < b := Nat.pos_of_ne_zero (fun h => NeZero.ne e (by rw [heb, h, mul_zero]))
  have hle := Nat.le_of_dvd hp hb
  have hd : 0 < d := Nat.gcd_pos_of_pos_right g (NeZero.pos e)
  change d = 1
  nlinarith

namespace Failure

variable (R : Failure J D.v)

/-- At every full-circle unit one obtains a projected logarithmic equation,
with an explicitly constrained root. -/
theorem equation (H : Ordinary.Archimedean D) (u : (ZMod R.Q)ˣ) :
    ∃ t : ℂ, t ^ (2 * R.e) = (R.q.val : ℂ)⁻¹ ∧
      ∀ g : ℕ, 0 < g → g < R.e →
        Tendsto (fun n : ℕ =>
          (∑ k ∈ range n, term t (fun a => W R.B.w (u.val * a)) (R.e * k + g)) +
            ∑ k ∈ range n, term (star t) (fun a => W R.B.w (-(u.val * a)))
              (R.e * (k + 1) - g)) atTop (𝓝 0) := by
  obtain ⟨χ, _, hc⟩ := R.B.eigen
  obtain ⟨t, ht, hL⟩ := embedded (e := R.e) H R.q R.B.w R.relation u
  exact ⟨t, ht, fun _ hg hge => log_limit R.B.full' χ R.B.w hc u t
    (root_norm R.q R.e t ht).2.1 hL hg hge⟩

/-- For any admissible analytic tail multiplier, a surviving maximal
frequency forces a strict upper bound on the period. -/
theorem arch (H : Ordinary.Archimedean D) {B : ℝ} (hB : 2 ≤ B)
    (hr : tailRatio (Real.sqrt R.q.val) B < 1) :
    ∃ g : ℕ, 0 < g ∧ g ∣ 2 * R.M ∧ g.Coprime R.e ∧ (R.e : ℝ) < B * g := by
  obtain ⟨χ, hi, hc⟩ := R.B.eigen
  obtain ⟨g, u, hg, hd, hn, hm⟩ := maximal_frequency R.B.full' χ hi R.B.w R.B.nonzero hc
  refine ⟨g, hg, hd, coprime_divisor R.B.full' χ hi R.B.w hc u hn, ?_⟩
  by_contra! h
  have hge : g < R.e := by
    have hgp : (0 : ℝ) < g := by exact_mod_cast hg
    exact_mod_cast lt_of_lt_of_le (show (g : ℝ) < B * g by nlinarith) h
  obtain ⟨t, ht, he⟩ := R.equation H u
  obtain ⟨ha, hb, hne⟩ := root_norm R.q R.e t ht
  exact limit_contradiction (show 1 < Real.sqrt R.q.val by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one
      (show 1 < (R.q.val : ℝ) by exact_mod_cast R.q.property.one_lt))
    hB hr hg h ha hb.le hne (fun a => W R.B.w (u.val * a))
    (fun a => W R.B.w (-(u.val * a))) hn (fun _ => hm _) (fun _ => hm _) (he g hg hge)

end Failure


end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
