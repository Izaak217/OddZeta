module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingRowRank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The root filter on actual complex values and their logarithmic steps · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open ZMod

variable {N h k m : ℕ} [NeZero N] {t η β μ : ℂ} {a : ℝ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {v : ℂ → V}

/-- The phase-twisted numerical value for a complex base β. -/
def phaseValue (β : ℂ) (k : ℕ) (a : ℝ) (μ : ℂ) : ℂ :=
  ∑' n : ℕ, μ ^ n * (β⁻¹ ^ n / ((n : ℂ) + a) ^ k)

/-- The phase can equivalently be incorporated into the complex damping. -/
theorem phaseValue_eq (β : ℂ) (k : ℕ) (a : ℝ) (μ : ℂ) :
    phaseValue β k a μ = phi (β⁻¹ * μ) k a := by
  rw [phaseValue, phi]
  refine tsum_congr fun n => ?_
  rw [mul_pow]
  ring

/-- Exact filter coefficient, with the row and phase factors both inverted. -/
def filterCoeff (h k : ℕ) (t η : ℂ) (j : ZMod N) : ℂ :=
  (N : ℂ) ^ (k - 1) * (t ^ h)⁻¹ * ((η * stdAddChar j) ^ h)⁻¹

/-- A root of unity is algebraic. -/
theorem root_mem (hm : 0 < m) (hη : η ^ m = 1) : η ∈ algebraicClosure ℚ ℂ := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨j, rfl, _⟩ := phase_unique hη
  exact phase_mem j

/-- The filter coefficients are algebraic when the base radical is algebraic. -/
theorem filterCoeff_mem (h k : ℕ) (ht : t ∈ algebraicClosure ℚ ℂ)
    (hη : η ∈ algebraicClosure ℚ ℂ) (j : ZMod N) :
    filterCoeff h k t η j ∈ algebraicClosure ℚ ℂ :=
  mul_mem (mul_mem (pow_mem (natCast_mem _ _) _) (inv_mem (pow_mem ht _)))
    (inv_mem (pow_mem (mul_mem hη (phase_mem j)) _))

/-- A root of an inverse base of modulus greater than one lies in the disk. -/
theorem root_disk (hβ : 1 < ‖β‖) (ht : t ^ N = β⁻¹) : ‖t‖ < 1 ∧ t ≠ 0 := by
  have he : ‖t‖ ^ N = ‖β‖⁻¹ := by rw [← norm_pow, ht, norm_inv]
  constructor
  · by_contra! h
    exact (inv_lt_one_of_one_lt₀ hβ).not_ge (he ▸ one_le_pow₀ h (n := N))
  · intro hz
    rw [hz, norm_zero, zero_pow (NeZero.ne N)] at he
    exact (inv_pos.mpr (show 0 < ‖β‖ by linarith)).ne he

/-- The exact finite root filter for positive weights and every shift in (0,1].
There is no real or principal-branch requirement on t or η. -/
theorem filtered_value (hβ : 1 < ‖β‖) (ht : t ^ N = β⁻¹)
    (hη : η ^ N = μ) (hu : ‖η‖ = 1) (hh : 0 < h) (hhN : h ≤ N) (hk : 0 < k) :
    phaseValue β k ((h : ℝ) / N) μ =
      ∑ j : ZMod N, filterCoeff h k t η j * li (t * (η * stdAddChar j)) k := by
  have hte := root_disk hβ ht
  have hn : ‖t * η‖ < 1 := by rw [norm_mul, hu, mul_one]; exact hte.1
  have hη0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have hr := phi_eq_li_sum N hn (mul_ne_zero hte.2 hη0) hh hhN hk
  rw [mul_pow, ht, hη] at hr
  rw [phaseValue_eq, hr, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [filterCoeff, mul_assoc t, mul_pow, mul_pow, mul_inv, mul_inv]
  ring

omit [Module ℂ V] in
/-- The bracket of the inverse of an algebraic argument. -/
theorem bracket_inv (hv : IsBracket v) (ht : t ∈ algebraicClosure ℚ ℂ) (hn : t ≠ 0) :
    v t⁻¹ = -v t := by
  have h := hv (inv_mem ht) ht (inv_ne_zero hn) hn
  rw [inv_mul_cancel₀ hn, hv.one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- Torsion phases vanish in every logarithmic step. -/
theorem bracket_root (hv : IsBracket v) (hm : 0 < m) (hη : η ^ m = 1) : v η = 0 := by
  have he := hv.pow (root_mem hm hη) (root_nonzero hm hη) m
  rw [hη, hv.one] at he
  exact (smul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

/-- All points in the fiber have the same step, with the negative sign and
the inverse of the exact denominator. -/
theorem argument_step (hv : IsBracket v) (ha : t ∈ algebraicClosure ℚ ℂ) (ht : t ≠ 0)
    (hβ : t ^ N = β⁻¹) (hm : 0 < m) (hη : η ^ m = 1) (j : ZMod N) :
    v (t * (η * stdAddChar j)) = (-(N : ℂ)⁻¹) • v β := by
  have he : v β = -((N : ℂ) • v t) := by
    rw [show β = (t ^ N)⁻¹ by rw [hβ, inv_inv],
      bracket_inv hv (pow_mem ha _) (pow_ne_zero _ ht), hv.pow ha ht]
  rw [hv ha (mul_mem (root_mem hm hη) (phase_mem j)) ht
    (mul_ne_zero (root_nonzero hm hη) (phase_nonzero j)),
    hv (root_mem hm hη) (phase_mem j) (root_nonzero hm hη) (phase_nonzero j),
    bracket_root hv hm hη, bracket_root hv (NeZero.pos N) (phase_pow_period j),
    add_zero, add_zero, he, neg_smul, smul_neg, neg_neg, inv_smul_smul₀ (NeZero.ne (N : ℂ))]


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
