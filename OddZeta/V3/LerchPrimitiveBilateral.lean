module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveArch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The negative and positive integers in the absolute-logarithm expansion · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


open Filter
open scoped Topology

variable {Q : ℕ} [NeZero Q]

/-- The bilateral coefficient at an arbitrary integer. The Fourier weight
is never conjugated. The index zero has value zero by the division convention. -/
def bilateral (r γ : ℂ) (w : ZMod Q → ℂ) (u : ZMod Q) (n : ℤ) : ℂ :=
  r ^ n.natAbs * γ ^ n / (n.natAbs : ℂ) * W w (u * (n : ZMod Q))

/-- The nonnegative part has the original phase. -/
theorem bilateral_nat (r γ : ℂ) (w : ZMod Q → ℂ) (u : ZMod Q) (k : ℕ) :
    bilateral r γ w u k = term (r * γ) (fun j ↦ W w (u * j)) k := by
  simp only [bilateral,term,Int.natAbs_natCast,zpow_natCast,mul_pow,Int.cast_natCast]

/-- Conjugation in the absolute logarithm inverts the phase of a unit. -/
theorem star_unit {γ : ℂ} (hγ : ‖γ‖ = 1) : star γ = γ⁻¹ := by
  have hn : γ ≠ 0 := norm_ne_zero_iff.mp (by rw [hγ]; exact one_ne_zero)
  rw [Complex.star_def,← one_div,eq_div_iff hn,mul_comm,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,hγ,one_pow,Complex.ofReal_one]

/-- The negative-integer part uses the reciprocal phase and the negative
Fourier index, without imposing any realness on the coefficient array. -/
theorem bilateral_neg {r γ : ℂ} (hr : star r = r) (hγ : ‖γ‖ = 1)
    (w : ZMod Q → ℂ) (u : ZMod Q) (k : ℕ) :
    bilateral r γ w u (-(k : ℤ)) =
      term (star (r * γ)) (fun j ↦ W w (-(u * j))) k := by
  simp only [bilateral,term,Int.natAbs_neg,Int.natAbs_natCast,zpow_neg,zpow_natCast,
    star_mul',hr,star_unit hγ,mul_pow,inv_pow,Int.cast_neg,Int.cast_natCast,mul_neg]

/-- Absolute convergence for every arbitrary choice of integer frequencies. -/
theorem terms_summable {t : ℂ} (ht : ‖t‖ < 1) (w : ZMod Q → ℂ) (a : ℕ → ZMod Q) :
    Summable (fun n ↦ term t (fun j ↦ W w (a j)) n) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg t) ht).mul_right (∑ b, ‖w b‖)) ?_
  intro n
  rw [norm_term]
  have hm : ‖W w (a n)‖ ≤ ∑ b, ‖w b‖ := by
    unfold W
    exact (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ by rw [norm_mul,phase_norm,mul_one])
  refine mul_le_mul ?_ hm (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
  rcases n.eq_zero_or_pos with h|h
  · simp [h]
  · exact div_le_self (pow_nonneg (norm_nonneg _) _) (by exact_mod_cast h)

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
