module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchRadicals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Both signs at the endpoints and the weight-one affine term · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset ZMod

variable {N : ℕ} [NeZero N] {z : ℂ}

/-- The two additive characters of order dividing two have signs + and -. -/
theorem phase_two : stdAddChar (1 : ZMod 2) = -1 := by
  rcases sq_eq_one_iff.mp (phase_pow_period (1 : ZMod 2)) with h | h
  · exact (one_ne_zero (ZMod.injective_stdAddChar
      (h.trans (AddChar.map_zero_eq_one stdAddChar).symm))).elim
  · exact h

/-- Evaluate a sum over both signs without a real-branch choice for either root. -/
theorem sum_signs {A : Type*} [AddCommMonoid A] (f : ZMod 2 → A) :
    ∑ i, f i = f 0 + f 1 := by
  rw [show (univ : Finset (ZMod 2)) = {0, 1} by rfl,
    sum_insert (by simp), sum_singleton]

/-- The positive damping radical at the endpoints is the inverse of the real square root. -/
theorem radial_two (p : ℕ) : radial p 2 = (Real.sqrt p : ℂ)⁻¹ := by
  rw [radial, Nat.cast_ofNat, ← one_div (2 : ℝ), ← Real.sqrt_eq_rpow, Real.sqrt_inv, Complex.ofReal_inv]

/-- At a half shift all positive odd powers are selected, including the initial one. -/
theorem phi_half (hz : ‖z‖ < 1) (hz0 : z ≠ 0) {k : ℕ} (hk : 0 < k) :
    phi (z ^ 2) k (1 / 2) =
      (2 : ℂ) ^ (k - 1) * z⁻¹ * (li z k - li (-z) k) := by
  have he := phi_eq_li_sum 2 hz hz0 (show 0 < 1 by norm_num) (by norm_num) hk
  rw [sum_signs] at he
  simpa only [Nat.cast_one, Nat.cast_ofNat, pow_one, AddChar.map_zero_eq_one, phase_two,
    inv_one, inv_neg, one_mul, mul_one, mul_neg, neg_mul, sub_eq_add_neg] using he

/-- For the trivial profile the half shift at order one is an ordinary real logarithm. -/
theorem dirichlet_one_half_log {p : ℕ} (hp : 1 < p) :
    dirichlet (1 : DirichletCharacter ℂ 1) p 1 (1 / 2) =
      (Real.sqrt p : ℂ) * Real.log ((Real.sqrt p + 1) / (Real.sqrt p - 1)) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hr : 1 < Real.sqrt p := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hp'
  have hr0 : 0 < Real.sqrt p := zero_lt_one.trans hr
  have h1 : 0 < 1 - (Real.sqrt p)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hr)
  have h2 : 0 < 1 + (Real.sqrt p)⁻¹ := by positivity
  have he : (Real.sqrt p + 1) / (Real.sqrt p - 1) =
      (1 + (Real.sqrt p)⁻¹) / (1 - (Real.sqrt p)⁻¹) := by
    have h3 := sub_pos.mpr hr
    field_simp
  have hz := radial_norm_lt_one hp 2
  rw [dirichlet_one, ← radial_pow p 2, phi_half hz (radial_ne_zero hp 2) (by norm_num),
    li_one hz, li_one (by rw [norm_neg]; exact hz), radial_two, he, Real.log_div h2.ne' h1.ne',
    Complex.ofReal_sub, Complex.ofReal_log h2.le, Complex.ofReal_log h1.le,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_inv]
  simp only [Nat.sub_self, pow_zero, one_mul, inv_inv, sub_neg_eq_add]
  ring

/-- At -1 the inverse Fourier series computes the correction from the second sign. -/
theorem coefficients_neg_one (c : ZMod N → ℂ) :
    ∑ j : ZMod N, coefficients N c j * (stdAddChar j)⁻¹ = c (-1) := by
  have he := congrFun (dft.symm_apply_apply c) (-1)
  rw [invDFT_apply, smul_eq_mul, mul_sum] at he
  refine Eq.trans (sum_congr rfl fun j _ => ?_) he
  rw [coefficients_apply, smul_eq_mul, mul_neg, mul_one, AddChar.map_neg_eq_inv,
    mul_assoc, mul_comm (dft c j)]

/-- The total coefficient of log sqrt(p) vanishes at the half shift and equals twice
the profile at -1 at shift one. -/
theorem endpoint_total (c : ZMod N → ℂ) {h : ℕ} (hh : 0 < h) (hh2 : h ≤ 2) :
    (∑ j : ZMod N, ∑ i : ZMod 2, coefficients N c j * (phaseRoot j i ^ h)⁻¹) =
      if h = 2 then 2 * c (-1) else 0 := by
  rcases (show h = 1 ∨ h = 2 by omega) with rfl | rfl
  · rw [ite_eq_right (by norm_num)]
    refine sum_eq_zero fun j _ => ?_
    rw [sum_signs]
    simp only [phaseRoot, phase_two, AddChar.map_zero_eq_one, mul_neg, mul_one,
      pow_one, inv_neg, add_neg_cancel]
  · rw [ite_eq_left rfl, ← coefficients_neg_one c, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_signs]
    simp only [phaseRoot_pow, two_mul]

/-- Logarithmic representative of the class Z in §8.422. The normalization factor
and the explicit scalar logarithm are kept outside this sum. -/
def endpointLog (p h : ℕ) (c : ZMod N → ℂ) : ℂ :=
  ∑ j : ZMod N, ∑ i : ZMod 2, coefficients N c j * (phaseRoot j i ^ h)⁻¹ *
    Complex.log ((Real.sqrt p : ℂ) - phaseRoot j i)

/-- Factoring the positive real scale out of the principal logarithm creates no period term. -/
theorem li_endpoint_one {p : ℕ} (hp : 1 < p) (j : ZMod N) (i : ZMod 2) :
    li (radial p 2 * phaseRoot j i) 1 =
      Real.log (Real.sqrt p) - Complex.log ((Real.sqrt p : ℂ) - phaseRoot j i) := by
  have hc := radial_phase_norm_lt_one hp j i
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hr : 0 < Real.sqrt p := Real.sqrt_pos.mpr (zero_lt_one.trans hp')
  have hr0 : (Real.sqrt p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hs : 1 - radial p 2 * phaseRoot j i ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he, norm_one] at hc
    exact lt_irrefl _ hc
  have he : (Real.sqrt p : ℂ) - phaseRoot j i =
      (Real.sqrt p : ℂ) * (1 - radial p 2 * phaseRoot j i) := by
    rw [radial_two, mul_sub, mul_one, mul_inv_cancel_left₀ hr0]
  rw [li_one hc, he, Complex.log_ofReal_mul hr hs]
  ring

/-- Exact weight-one affine formula for both endpoints and all periodic profiles.
The correction is retained even when it belongs to the benchmark field. -/
theorem twist_endpoint_one (c : ZMod N → ℂ) {p h : ℕ} (hp : 1 < p)
    (hh : 0 < h) (hh2 : h ≤ 2) :
    twist c (p : ℂ)⁻¹ 1 ((h : ℝ) / 2) =
      (Real.sqrt p : ℂ) ^ h *
        ((if h = 2 then c (-1) * Real.log p else 0) - endpointLog p h c) := by
  have he := twist_eq_li_sum 2 c (radial_norm_lt_one hp 2) (radial_ne_zero hp 2)
    hh hh2 (show 0 < 1 by norm_num)
  rw [radial_pow] at he
  simp only [Nat.cast_ofNat, Nat.sub_self, pow_zero, one_mul, li_endpoint_one hp, mul_sub,
    sum_sub_distrib, ← sum_mul, endpoint_total c hh hh2] at he
  rw [he, radial_two, inv_pow, inv_inv, endpointLog]
  rw [Real.log_sqrt (Nat.cast_nonneg _), Complex.ofReal_div, Complex.ofReal_ofNat]
  split <;> ring

/-- For every Dirichlet character the coefficient at the whole shift is its parity sign.
No parity condition is imposed on the family. -/
theorem dirichlet_endpoint_one (χ : DirichletCharacter ℂ N) {p h : ℕ} (hp : 1 < p)
    (hh : 0 < h) (hh2 : h ≤ 2) :
    dirichlet χ p 1 ((h : ℝ) / 2) =
      (Real.sqrt p : ℂ) ^ h *
        ((if h = 2 then χ (-1) * Real.log p else 0) - endpointLog p h χ) :=
  twist_endpoint_one χ hp hh hh2

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
