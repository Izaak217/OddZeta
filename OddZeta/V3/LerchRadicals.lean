module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPolylog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Damped Dirichlet and periodic coordinates on the radical circle · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset ZMod

variable {N Q : ℕ} [NeZero N] [NeZero Q] {z : ℂ}

/-- Choose one Q-th root of each N-periodic phase. The next coordinate enumerates its
entire fiber, so no theorem depends on the choice. -/
def liftPhase (Q : ℕ) [NeZero Q] (j : ZMod N) : ℂ :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq (stdAddChar j)
    (Nat.pos_of_ne_zero (NeZero.ne Q)))

/-- Characterizing equation for the chosen lift. -/
theorem liftPhase_pow (Q : ℕ) [NeZero Q] (j : ZMod N) :
    liftPhase Q j ^ Q = stdAddChar j :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (stdAddChar j)
    (Nat.pos_of_ne_zero (NeZero.ne Q)))

/-- Each chosen lift lies on the unit circle. -/
theorem liftPhase_norm (Q : ℕ) [NeZero Q] (j : ZMod N) : ‖liftPhase Q j‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (NeZero.ne Q)).mp
  rw [← norm_pow, liftPhase_pow, phase_norm, one_pow]

/-- The chosen lift is never zero. -/
theorem liftPhase_ne_zero (Q : ℕ) [NeZero Q] (j : ZMod N) : liftPhase Q j ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [liftPhase_norm]; exact one_ne_zero)

/-- The i-th root of the j-th phase. -/
def phaseRoot (j : ZMod N) (i : ZMod Q) : ℂ := liftPhase Q j * stdAddChar i

/-- The root belongs to the designated phase fiber. -/
theorem phaseRoot_pow (j : ZMod N) (i : ZMod Q) : phaseRoot j i ^ Q = stdAddChar j := by
  rw [phaseRoot, mul_pow, liftPhase_pow, phase_pow_period, mul_one]

/-- The root is a unit in the complex norm. -/
theorem phaseRoot_norm (j : ZMod N) (i : ZMod Q) : ‖phaseRoot j i‖ = 1 := by
  rw [phaseRoot, norm_mul, liftPhase_norm, phase_norm, one_mul]

/-- Every Q-th root of this phase occurs exactly once. -/
theorem phaseRoot_unique (j : ZMod N) {w : ℂ} (hw : w ^ Q = stdAddChar j) :
    ∃! i : ZMod Q, phaseRoot j i = w := by
  have he : (w / liftPhase Q j) ^ Q = 1 := by
    rw [div_pow, hw, liftPhase_pow, div_self]
    exact norm_ne_zero_iff.mp (by rw [phase_norm]; exact one_ne_zero)
  obtain ⟨i, hi, huniq⟩ := phase_unique he
  refine ⟨i, ?_, fun b hb => huniq b ?_⟩
  · change phaseRoot j i = w
    rw [phaseRoot, hi, mul_div_cancel₀ _ (liftPhase_ne_zero Q j)]
  · change stdAddChar b = w / liftPhase Q j
    rw [eq_div_iff (liftPhase_ne_zero Q j), mul_comm]
    exact hb

/-- Across all phases the indexing covers precisely the QN-th roots of unity, once each. -/
theorem phaseRoot_complete {w : ℂ} :
    w ^ (Q * N) = 1 ↔ ∃! b : ZMod N × ZMod Q, phaseRoot b.1 b.2 = w := by
  rw [pow_mul]
  constructor
  · intro hw
    obtain ⟨j, hj, hjuniq⟩ := phase_unique hw
    obtain ⟨i, hi, hiuniq⟩ := phaseRoot_unique j hj.symm
    refine ⟨(j, i), hi, ?_⟩
    rintro ⟨j', i'⟩ h'
    change phaseRoot j' i' = w at h'
    have hje : j' = j := hjuniq j' (by rw [← h', phaseRoot_pow])
    subst j'
    exact Prod.ext rfl (hiuniq i' h')
  · rintro ⟨b, hb, _⟩
    rw [← hb, phaseRoot_pow, phase_pow_period]

/-- Positive real damping root treated as a complex number, equal to p to the power -1/Q. -/
def radial (p Q : ℕ) : ℂ :=
  (((p : ℝ)⁻¹ ^ ((Q : ℝ)⁻¹) : ℝ) : ℂ)

/-- Real normalization of the chosen damping root. -/
theorem radial_pow (p Q : ℕ) [NeZero Q] : radial p Q ^ Q = (p : ℂ)⁻¹ := by
  rw [radial, ← Complex.ofReal_pow, Real.rpow_inv_natCast_pow (by positivity) (NeZero.ne Q),
    Complex.ofReal_inv, Complex.ofReal_natCast]

/-- All arguments of the polylogarithms in the transform lie strictly in the open disk. -/
theorem radial_norm_lt_one {p : ℕ} (hp : 1 < p) (Q : ℕ) [NeZero Q] :
    ‖radial p Q‖ < 1 := by
  rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne Q), ← norm_pow, radial_pow]
  exact norm_reciprocal_lt_one hp

/-- The damping root has a multiplicative inverse. -/
theorem radial_ne_zero {p : ℕ} (hp : 1 < p) (Q : ℕ) [NeZero Q] : radial p Q ≠ 0 := by
  intro he
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hw := radial_pow p Q
  rw [he, zero_pow (NeZero.ne Q)] at hw
  exact inv_ne_zero hp0 hw.symm

/-- Every radical argument in (5) belongs to the disk, with modulus independent of phase. -/
theorem radial_phase_norm_lt_one {p : ℕ} (hp : 1 < p) (j : ZMod N) (i : ZMod Q) :
    ‖radial p Q * phaseRoot j i‖ < 1 := by
  rw [norm_mul, phaseRoot_norm, mul_one]
  exact radial_norm_lt_one hp Q

/-- The entire frequency fiber of a phase, with the correct positive-power shift. -/
theorem modes_eq_li_sum (Q : ℕ) [NeZero Q] (j : ZMod N) (hz : ‖z‖ < 1) (hz0 : z ≠ 0)
    {h k : ℕ} (hh : 0 < h) (hhQ : h ≤ Q) (hk : 0 < k) :
    modes N (z ^ Q) k ((h : ℝ) / Q) j = (Q : ℂ) ^ (k - 1) * (z ^ h)⁻¹ *
      ∑ i : ZMod Q, (phaseRoot j i ^ h)⁻¹ * li (z * phaseRoot j i) k := by
  have hnorm : ‖z * liftPhase Q j‖ < 1 := by rw [norm_mul, liftPhase_norm, mul_one]; exact hz
  have he := phi_eq_li_sum Q hnorm (mul_ne_zero hz0 (liftPhase_ne_zero Q j)) hh hhQ hk
  rw [mul_pow, liftPhase_pow] at he
  rw [modes, he, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [phaseRoot, mul_assoc z, mul_pow, mul_pow, mul_inv, mul_inv]
  ring

/-- The synthesis formula (5), for arbitrary periodic coefficients and arbitrary positive
rational shifts up to one. Both root indices run over complete residue systems. -/
theorem twist_eq_li_sum (Q : ℕ) [NeZero Q] (c : ZMod N → ℂ) (hz : ‖z‖ < 1) (hz0 : z ≠ 0)
    {h k : ℕ} (hh : 0 < h) (hhQ : h ≤ Q) (hk : 0 < k) :
    twist c (z ^ Q) k ((h : ℝ) / Q) = (Q : ℂ) ^ (k - 1) * (z ^ h)⁻¹ *
      ∑ j : ZMod N, ∑ i : ZMod Q, coefficients N c j * (phaseRoot j i ^ h)⁻¹ *
        li (z * phaseRoot j i) k := by
  have hnorm : ‖z ^ Q‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (NeZero.ne Q)
  have hQ : 0 < Q := Nat.pos_of_ne_zero (NeZero.ne Q)
  rw [twist_eq_sum_modes c hnorm k (by positivity), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [modes_eq_li_sum Q j hz hz0 hh hhQ hk, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- Synthesis (5) for all Dirichlet characters, primitive or imprimitive and of either parity.
Taking Q = 2e includes h = Q at shift one and both endpoint shifts at Q = 2. -/
theorem dirichlet_eq_li_sum (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ N) {p h k : ℕ}
    (hp : 1 < p) (hh : 0 < h) (hhQ : h ≤ Q) (hk : 0 < k) :
    dirichlet χ p k ((h : ℝ) / Q) = (Q : ℂ) ^ (k - 1) * (radial p Q ^ h)⁻¹ *
      ∑ j : ZMod N, ∑ i : ZMod Q, coefficients N χ j * (phaseRoot j i ^ h)⁻¹ *
        li (radial p Q * phaseRoot j i) k := by
  rw [dirichlet, ← radial_pow p Q]
  exact twist_eq_li_sum Q χ (radial_norm_lt_one hp Q) (radial_ne_zero hp Q) hh hhQ hk

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
