module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientInterior
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientWeighted · v3.0.0

The surviving harmonic contribution is included in the top slot,
after convergence. Every available filtered sample is consequently
one rational linear form in the circular vector.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window

open Polynomial Finset Filter Topology EulerWindow

variable {E : Subfield ℂ}

variable {s b h j n : ℕ} {D B K W : ℚ[X]} {Y : ℕ → ℂ}

/-- Rational weight of the harmonic correction in normalized circle coordinates. -/
def weight (s : ℕ) (W K : ℚ[X]) : ℚ :=
  W.eval 1 * K.eval 1 * (ratio s)⁻¹

/-- At the limit the top eta correction agrees with the harmonic contribution. -/
theorem weight_tendsto (hs : 1 < s) (W K : ℚ[X]) :
    Tendsto (fun M => ((weight s W K * slots s M (last (by omega)) -
      W.eval 1 * (K.eval 1 * harmonic ℚ s M) : ℚ) : ℂ)) atTop (𝓝 0) := by
  have he : (weight s W K : ℂ) * circleLimit s (last (by omega)) =
      ((W.eval 1 : ℚ) : ℂ) * (((K.eval 1 : ℚ) : ℂ) * riemannZeta s) := by
    rw [weight, Rat.cast_mul, Rat.cast_mul, mul_assoc, last, harmonic_slot hs, mul_assoc]
  have ht := ((slots_tendsto s (last (by omega))).const_mul (weight s W K : ℂ)).sub
    (((harmonic_tendsto hs).const_mul ((K.eval 1 : ℚ) : ℂ)).const_mul ((W.eval 1 : ℚ) : ℂ))
  rw [he, sub_self] at ht
  simpa only [Rat.cast_sub, Rat.cast_mul, harmonic_cast] using ht

/-- Any finite filtered identity yields the corresponding visible limit,
with the harmonic term absorbed only at the limiting stage. -/
theorem Actual.linear_visible (hs : 1 < s) (ha : Actual D K B s b h Y)
    (hy : ∀ k < n + W.natDegree + 1, Y k ∈ E) (hj : j ≤ n)
    (L : (Coord s → ℚ) →ₗ[ℚ] ℚ)
    (he : ∀ M, b + j*h + W.natDegree * h ≤ M →
      window W (corrected D K B s M) (b+j*h) h =
        W.eval 1 * (K.eval 1 * harmonic ℚ s M) + L (slots s M)) :
    Visible E fun M => weight s W K * slots s M (last (by omega)) + L (slots s M) := by
  obtain ⟨a, ha', hy'⟩ := ha.window_visible hy hj
  have ht := hy'.add (weight_tendsto hs W K)
  rw [add_zero] at ht
  refine ⟨a, ha', ht.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (b + j*h + W.natDegree*h)] with M hm
  rw [he M hm, ← Rat.cast_add]
  congr 1
  ring

/-- A strict interior point never collides with either circular node. -/
theorem disk_circle {x : ℚ} (hx : ‖(x : ℂ)‖ < 1) (hh : 0 < h) (r : ℕ) :
    (x ^ h) ^ 2 ≠ (-1 : ℚ) ^ (h * r) := by
  intro he
  have he' := congrArg (fun q : ℚ => ‖(q : ℂ)‖) he
  simp only [Rat.cast_pow, Rat.cast_neg, Rat.cast_one, norm_pow, norm_neg,
    norm_one, one_pow] at he'
  exact (pow_lt_one₀ (pow_nonneg (norm_nonneg _) _)
    (pow_lt_one₀ (norm_nonneg _) hx hh.ne') (by decide : 2 ≠ 0)).ne he'


end OddZeta.V3.Quotient.Window

#lint+ docBlameThm
