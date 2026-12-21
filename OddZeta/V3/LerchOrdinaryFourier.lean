module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchEndpoints
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Strict sign of every radial logarithm Fourier coefficient · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset ZMod
open scoped ComplexConjugate


namespace Ordinary

variable {N p h : ℕ} [NeZero N]

/-- Positive real values of the untwisted series in the disk. -/
theorem positive_phi (hp : 1 < p) {a : ℝ} (ha : 0 < a) :
    ∃ u : ℝ, 0 < u ∧ phi (p : ℂ)⁻¹ 1 a = u := by
  let f := fun n : ℕ => ((p : ℝ)⁻¹) ^ n / ((n : ℝ) + a)
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have he (n) : (f n : ℂ) = ((p : ℂ)⁻¹) ^ n / ((n : ℂ) + a) ^ 1 := by
    simp only [f, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_inv,
      Complex.ofReal_natCast, Complex.ofReal_add, pow_one]
  have ht : Summable f := by
    rw [← Complex.summable_ofReal]
    simp only [he]
    exact summable_phi (norm_reciprocal_lt_one hp) 1 ha
  refine ⟨_, ht.tsum_pos (fun n => by unfold f; positivity) 0 (by unfold f; positivity), ?_⟩
  rw [Complex.ofReal_tsum, phi]
  exact tsum_congr fun n => (he n).symm

/-- The full Fourier sum of the first polylogarithm on the radial circle. -/
def liSum (p N : ℕ) [NeZero N] (h : ℕ) : ℂ :=
  ∑ i : ZMod N, (stdAddChar i ^ h)⁻¹ * li (radial p N * stdAddChar i) 1

/-- Every positive shift has a strictly positive Fourier coefficient, including h = N. -/
theorem positive_li (hp : 1 < p) (hh : 0 < h) (hhN : h ≤ N) :
    ∃ u : ℝ, 0 < u ∧ liSum p N h = u := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  obtain ⟨u, hu, he⟩ := positive_phi hp (div_pos hh' hn)
  have ht := phi_eq_li_sum N (radial_norm_lt_one hp N) (radial_ne_zero hp N)
    hh hhN (by decide : 0 < 1)
  rw [radial_pow, he, Nat.sub_self, pow_zero, one_mul] at ht
  refine ⟨(((p : ℝ)⁻¹ ^ ((N : ℝ)⁻¹)) ^ h) * u, by positivity, ?_⟩
  rw [Complex.ofReal_mul, Complex.ofReal_pow, ht, ← radial, mul_inv_cancel_left₀
    (pow_ne_zero _ (radial_ne_zero hp N))]
  rfl

/-- Real logarithm of the reciprocal norm of a nonvanishing complementary factor. -/
def logValue (x : ℂ) : ℂ := -(Real.log ‖1 - x‖ : ℂ)

/-- The corresponding Fourier sum is taken without the 1/N normalization. -/
def logSum (p N : ℕ) [NeZero N] (h : ℕ) : ℂ :=
  ∑ i : ZMod N, (stdAddChar i ^ h)⁻¹ * logValue (radial p N * stdAddChar i)

/-- Conjugation changes the sign of the additive Fourier coordinate. -/
theorem conjugate_weight (i : ZMod N) (hh : h ≤ N) :
    conj ((stdAddChar i ^ (N - h))⁻¹) = (stdAddChar i ^ h)⁻¹ := by
  have hn : stdAddChar i ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [phase_norm]; exact one_ne_zero)
  have hc : conj (stdAddChar i) = (stdAddChar i)⁻¹ := by
    rw [← one_div, eq_div_iff hn, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      phase_norm, one_pow, Complex.ofReal_one]
  rw [map_inv₀, map_pow, hc, inv_pow, inv_inv, ← one_div, eq_div_iff (pow_ne_zero h hn),
    ← pow_add, Nat.sub_add_cancel hh, phase_pow_period]

/-- Twice the real-logarithm coefficient is the sum of the two reflected
polylogarithm coefficients, with complex conjugation on the second. -/
theorem logSum_eq (hp : 1 < p) (hh : h ≤ N) :
    2 * logSum p N h = liSum p N h + conj (liSum p N (N - h)) := by
  rw [logSum, liSum, liSum, mul_sum, map_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hz : ‖radial p N * stdAddChar i‖ < 1 := by
    rw [norm_mul, phase_norm, mul_one]
    exact radial_norm_lt_one hp _
  rw [map_mul, conjugate_weight i hh, ← mul_add, Complex.add_conj, li_one hz, Complex.neg_re,
    Complex.log_re, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg, logValue, mul_left_comm]

/-- The zero frequency is represented by the last positive shift. -/
theorem liSum_zero (p N : ℕ) [NeZero N] : liSum p N 0 = liSum p N N := by
  simp only [liSum, pow_zero, phase_pow_period]

/-- No Fourier coefficient of the real radial logarithm vanishes. This includes
the constant coefficient and any integer representative of the frequency. -/
theorem positive_logSum (hp : 1 < p) (N : ℕ) [NeZero N] (h : ℕ) :
    ∃ u : ℝ, 0 < u ∧ logSum p N h = u := by
  have he (i : ZMod N) : stdAddChar i ^ (h % N) = stdAddChar i ^ h := by
    calc
      _ = stdAddChar i ^ (h % N + N * (h / N)) := by
        rw [pow_add, pow_mul, phase_pow_period, one_pow, mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  have hh := Nat.mod_lt h (NeZero.pos N)
  obtain ⟨v, hv, hv'⟩ := positive_li hp (Nat.sub_pos_of_lt hh) (Nat.sub_le N _)
  have hu : ∃ u : ℝ, 0 < u ∧ liSum p N (h % N) = u := by
    by_cases h0 : h % N = 0
    · rw [h0, liSum_zero]
      exact positive_li hp (NeZero.pos _) le_rfl
    · exact positive_li hp (Nat.pos_of_ne_zero h0) hh.le
  obtain ⟨u, hu, hu'⟩ := hu
  have ht := logSum_eq hp hh.le
  rw [hu', hv', Complex.conj_ofReal] at ht
  simp only [logSum, he] at ht
  refine ⟨(u + v) / 2, by positivity, ?_⟩
  rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat, eq_div_iff (by norm_num),
    mul_comm]
  exact ht

end Ordinary

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
