module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixLoopSeries
public import OddZeta.V3.LerchAlgebraic
public import OddZeta.V3.LerchIndex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixLerchField · v3.0.0

Rational-shift Lerch series, all their algebraic periodic twists and the
prime-damped character list as actual members of the original curve-period
field. All arguments below are independent of the approximation input.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace PeriodField

open Lerch

/-- The coefficient field of algebraic numbers embeds in the field used by (C). -/
theorem alg {z : ℂ} (hz : z ∈ AlgNumbers) : z ∈ curvePeriodField :=
  curvePeriodField.algebraMap_mem ⟨z,hz⟩

/-- The open disk, including the trivial value at zero. -/
theorem li_mem {z : ℂ} (ha : z ∈ AlgNumbers) (hz : ‖z‖ < 1) {k : ℕ} (hk : 0 < k) :
    li z k ∈ curvePeriodField := by
  by_cases h : z = 0
  · rw [h,li_eq_mul_phi,zero_mul]
    exact curvePeriodField.zero_mem
  have hp : Polylog.Point z :=
    ⟨ha,h,fun he => hz.ne (by rw [he,norm_one]),hz.le⟩
  exact hp.li_mem hk hz

/-- All rational shifts in the fundamental interval for any nonzero
algebraic root in the open disk. -/
theorem phi_pow_mem {z : ℂ} (ha : z ∈ AlgNumbers) (hz : ‖z‖ < 1) (h₀ : z ≠ 0)
    (Q : ℕ) [NeZero Q] {h k : ℕ} (hh : 0 < h) (hhQ : h ≤ Q) (hk : 0 < k) :
    phi (z^Q) k ((h:ℝ)/Q) ∈ curvePeriodField := by
  rw [phi_eq_li_sum Q hz h₀ hh hhQ hk]
  refine curvePeriodField.mul_mem (curvePeriodField.mul_mem
    (pow_mem (natCast_mem _ _) _) (inv_mem (pow_mem (alg ha) _))) ?_
  refine curvePeriodField.sum_mem fun i _ => curvePeriodField.mul_mem
    (inv_mem (pow_mem (alg (phase_mem i)) _)) ?_
  exact li_mem (AlgNumbers.mul_mem ha (phase_mem i))
    (by rw [norm_mul,phase_norm,mul_one]; exact hz) hk

/-- Every real reciprocal damping used by the shift windows. -/
theorem phi_mem {p : ℕ} (hp : 1 < p) (Q : ℕ) [NeZero Q]
    {h k : ℕ} (hh : 0 < h) (hhQ : h ≤ Q) (hk : 0 < k) :
    phi (p:ℂ)⁻¹ k ((h:ℝ)/Q) ∈ curvePeriodField := by
  rw [← radial_pow p Q]
  exact phi_pow_mem (radial_mem p Q) (radial_norm_lt_one hp Q) (radial_ne_zero hp Q)
    Q hh hhQ hk

/-- All larger positive rational shifts follow by translation.
The denominator need not be reduced. -/
theorem phi_positive {p : ℕ} (hp : 1 < p) (Q : ℕ) [NeZero Q]
    {h k : ℕ} (hh : 0 < h) (hk : 0 < k) :
    phi (p:ℂ)⁻¹ k ((h:ℝ)/Q) ∈ curvePeriodField := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    by_cases hq : h ≤ Q
    · exact phi_mem hp Q hh hq hk
    have hQ := Nat.pos_of_ne_zero (NeZero.ne Q)
    have hQ' : (0:ℝ) < Q := Nat.cast_pos.mpr hQ
    have hh' : 0 < h-Q := by omega
    have ha : (0:ℝ) < (↑(h-Q:ℕ):ℝ)/Q := by positivity
    have he := phi_shift (norm_reciprocal_lt_one hp) k ha
    have hs : (↑(h-Q:ℕ):ℝ)/Q + 1 = (h:ℝ)/Q := by
      rw [Nat.cast_sub (lt_of_not_ge hq).le]
      rw [sub_div,div_self hQ'.ne',sub_add_cancel]
    rw [hs] at he
    have ht := ih (h-Q) (by omega) hh'
    have h₀ : (p:ℂ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    rw [show phi (p:ℂ)⁻¹ k ((h:ℝ)/Q) =
      (phi (p:ℂ)⁻¹ k ((↑(h-Q:ℕ):ℝ)/Q) - 1 / (((↑(h-Q:ℕ):ℝ)/Q:ℝ):ℂ)^k) / (p:ℂ)⁻¹ by
        rw [he,add_sub_cancel_left,mul_div_cancel_left₀ _ h₀]]
    rw [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast]
    exact curvePeriodField.div_mem (curvePeriodField.sub_mem ht
      (curvePeriodField.div_mem (one_mem _) (pow_mem
        (curvePeriodField.div_mem (natCast_mem _ _) (natCast_mem _ _)) _)))
      (inv_mem (natCast_mem _ _))

/-- An algebraic periodic profile of arbitrary conductor and any
admissible rational shift. -/
theorem twist_mem {z : ℂ} (ha : z ∈ AlgNumbers) (hz : ‖z‖ < 1) (h₀ : z ≠ 0)
    {N : ℕ} [NeZero N] {c : ZMod N → ℂ} (hc : ∀ j, c j ∈ AlgNumbers)
    (Q : ℕ) [NeZero Q] {h k : ℕ} (hh : 0 < h) (hhQ : h ≤ Q) (hk : 0 < k) :
    twist c (z^Q) k ((h:ℝ)/Q) ∈ curvePeriodField := by
  rw [twist_eq_li_sum Q c hz h₀ hh hhQ hk]
  refine curvePeriodField.mul_mem (curvePeriodField.mul_mem
    (pow_mem (natCast_mem _ _) _) (inv_mem (pow_mem (alg ha) _))) ?_
  refine curvePeriodField.sum_mem fun j _ => curvePeriodField.sum_mem fun i _ =>
    curvePeriodField.mul_mem (curvePeriodField.mul_mem
      (alg (coefficients_mem le_rfl hc j)) (inv_mem (pow_mem (alg (phaseRoot_mem j i)) _))) ?_
  exact li_mem (AlgNumbers.mul_mem ha (phaseRoot_mem j i))
    (by rw [norm_mul,phaseRoot_norm,mul_one]; exact hz) hk

/-- Every actual entry of the enlarged prime-damped Lerch family lies
in the field used for the subspace theorem. -/
theorem index_mem (i : Lerch.Index) : i.value ∈ curvePeriodField := by
  rw [Lerch.Index.value,i.shift_eq,dirichlet,← radial_pow i.p i.level]
  exact twist_mem (radial_mem i.p i.level) (radial_norm_lt_one i.hp.one_lt _)
    (radial_ne_zero i.hp.one_lt _) (character_mem i.χ) i.level i.h_pos i.h_le i.hk

end PeriodField

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
