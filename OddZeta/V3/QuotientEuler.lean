module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientCircle
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientEuler · v3.0.0

The critical circular coordinates at every weight are nonzero rational multiples
of powers of π. The proof of the odd beta evaluation groups two adjacent terms
of the real sine series at one quarter. The first order uses the Leibniz limit.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient

open Finset Filter Topology

/-- Every positive-order beta value is strictly positive by the first two terms. -/
theorem beta_pos {k : ℕ} (hk : 0 < k) : 0 < beta k := by
  let f := fun n : ℕ => ((2 : ℝ) * n + 1) ^ k
  have hm : Antitone (fun n => (f n)⁻¹) := by
    intro m n hmn
    dsimp only [f]
    gcongr
  have ht : Tendsto (fun n => ∑ i ∈ range n, (-1 : ℝ) ^ i * (f i)⁻¹)
      atTop (𝓝 (beta k)) := by
    have ha := alternating_tendsto (a := 2) (b := 1) (by decide) (by decide) hk
    unfold alternatingPartial at ha
    simpa only [beta, f, Nat.cast_ofNat, Nat.cast_one, div_eq_mul_inv] using ha
  apply lt_of_lt_of_le _ (Antitone.alternating_series_le_tendsto ht hm 1)
  norm_num [sum_range_succ, f]
  have hp : (1 : ℝ) < 3 ^ k := one_lt_pow₀ (by norm_num) hk.ne'
  exact inv_lt_one_of_one_lt₀ hp

/-- Even partial sums of the sine series at a quarter are precisely beta partial sums. -/
theorem sine_quarter (k n : ℕ) :
    (∑ i ∈ range (n * 2), 1 / (i : ℝ) ^ k *
      Real.sin (2 * Real.pi * i * (1 / 4))) = alternatingPartial 2 1 k n := by
  induction n with
  | zero => simp [alternatingPartial]
  | succ n ih =>
    have he : 2 * Real.pi * (↑(n * 2) : ℝ) * (1 / 4) = n * Real.pi := by
      push_cast
      ring
    have ho : 2 * Real.pi * (↑(n * 2 + 1) : ℝ) * (1 / 4) =
        n * Real.pi + Real.pi / 2 := by
      push_cast
      ring
    rw [show (n + 1) * 2 = n * 2 + 1 + 1 by omega, sum_range_succ, sum_range_succ,
      ih, he, ho, Real.sin_nat_mul_pi, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi,
      mul_zero, add_zero]
    unfold alternatingPartial
    rw [sum_range_succ _ n, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      mul_comm (n : ℝ) 2]
    ring

/-- The odd beta coefficient expressed by a rational Bernoulli polynomial value.
The case k=0 is supplied separately by the first-order evaluation. -/
def betaFactor (k : ℕ) : ℚ :=
  if k = 0 then 1 / 4 else
    (-1 : ℚ) ^ (k + 1) * 2 ^ (2 * k + 1) / 2 / (Nat.factorial (2 * k + 1)) *
      (Polynomial.bernoulli (2 * k + 1)).eval (1 / 4)

/-- The complete odd beta evaluation, including weight one. -/
theorem beta_odd (k : ℕ) :
    beta (2 * k + 1) = (betaFactor k : ℝ) * Real.pi ^ (2 * k + 1) := by
  by_cases hk : k = 0
  · rw [hk]
    norm_num [beta_one, betaFactor]
    ring
  have ht := (hasSum_one_div_nat_pow_mul_sin hk
    (by norm_num : (1 / 4 : ℝ) ∈ Set.Icc 0 1)).tendsto_sum_nat.comp twice_tendsto
  simp only [Function.comp_def, sine_quarter] at ht
  have he : ((Polynomial.bernoulli (2 * k + 1)).map (algebraMap ℚ ℝ)).eval (1 / 4) =
      (((Polynomial.bernoulli (2 * k + 1)).eval (1 / 4) : ℚ) : ℝ) := by
    simpa using Polynomial.eval_map_apply (p := Polynomial.bernoulli (2 * k + 1))
      (algebraMap ℚ ℝ) (1 / 4)
  have ha := alternating_tendsto (a := 2) (b := 1) (by decide) (by decide)
    (show 0 < 2 * k + 1 by omega)
  unfold beta
  unfold alternatingPartial at ha ht
  rw [tendsto_nhds_unique ha ht, he, betaFactor, ite_eq_right hk]
  push_cast
  rw [mul_pow]
  ring

/-- The rational factor of every critical beta column is nonzero. -/
theorem betaFactor_ne_zero (k : ℕ) : betaFactor k ≠ 0 := by
  intro he
  have hp := beta_pos (show 0 < 2 * k + 1 by omega)
  rw [beta_odd, he, Rat.cast_zero, zero_mul] at hp
  exact lt_irrefl _ hp

/-- Rational scalar of the even zeta evaluation. -/
def zetaFactor (k : ℕ) : ℚ :=
  (-1 : ℚ) ^ (k + 1) * 2 ^ (2 * k - 1) * _root_.bernoulli (2 * k) /
    Nat.factorial (2 * k)

/-- Even zeta values in the normalization of the direct harmonic channel. -/
theorem zeta_even {k : ℕ} (hk : k ≠ 0) :
    riemannZeta ((2 * k : ℕ) : ℂ) = (zetaFactor k : ℂ) * (Real.pi : ℂ) ^ (2 * k) := by
  rw [Nat.cast_mul, Nat.cast_ofNat, riemannZeta_two_mul_nat hk, zetaFactor]
  push_cast
  ring

/-- The rational factor of every positive even zeta column is nonzero. -/
theorem zetaFactor_ne_zero {k : ℕ} (hk : k ≠ 0) : zetaFactor k ≠ 0 := by
  have hs : 1 < ((2 * k : ℕ) : ℂ).re := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_re]
    exact_mod_cast (show 1 < 2 * k by omega)
  intro he
  apply riemannZeta_ne_zero_of_one_lt_re hs
  rw [zeta_even hk, he, Rat.cast_zero, zero_mul]

end OddZeta.V3.Quotient

#lint+ docBlameThm
