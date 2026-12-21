module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientEuler
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Exact circular channels for one quotient window · v3.0.0

The noncritical channel keeps beta or a nonzero multiple of zeta,
including the logarithm at order one. The other channel is the rational
Euler multiple of the corresponding power of pi.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.EulerWindow

open Finset

/-- Residue giving a power of pi. -/
def peak (k : ℕ) : Fin 2 := if Even k then 1 else 0

/-- Complementary residue giving a noncritical value. -/
def side (k : ℕ) : Fin 2 := if Even k then 0 else 1

/-- The positive scaling factor in the eta channel, starting at k = 2. -/
def ratio (k : ℕ) : ℚ := (1 - 2 / 2 ^ k) / 2 ^ k

/-- Euler coefficient of the power of pi. -/
def factor (k : ℕ) : ℚ :=
  if Even k then ratio k * zetaFactor (k/2) else betaFactor (k/2)

/-- The ratio in the second circular coordinate never vanishes for k ≥ 2. -/
theorem ratio_ne_zero {k : ℕ} (hk : 1 < k) : ratio k ≠ 0 := by
  have h : (2 : ℚ) < 2 ^ k := by
    simpa using (pow_lt_pow_right₀ (show (1 : ℚ) < 2 by norm_num) hk)
  exact div_ne_zero (sub_ne_zero.mpr (ne_of_gt ((div_lt_one (by positivity)).mpr h)))
    (by positivity)

/-- Nonvanishing of the entire Euler diagonal. -/
theorem factor_ne_zero {k : ℕ} (hk : 0 < k) : factor k ≠ 0 := by
  unfold factor
  split
  · rename_i he
    obtain ⟨n, hn⟩ := he
    exact mul_ne_zero (ratio_ne_zero (by omega)) (zetaFactor_ne_zero (by omega))
  · exact betaFactor_ne_zero _

/-- The second orbit coordinate is a rational multiple of the zeta value. -/
theorem eta_ratio {k : ℕ} (hk : 1 < k) :
    (eta k : ℂ) / (2 : ℂ) ^ k = (ratio k : ℂ) * riemannZeta k := by
  rw [eta_gt_one hk, ratio]
  push_cast
  ring

/-- The first-order Euler coefficient selects a quarter of pi. -/
theorem factor_one : factor 1 = 1 / 4 := by norm_num [factor, betaFactor]

/-- Exact power of pi in the critical residue. -/
theorem peak_eq (s : ℕ) (j : Fin s) :
    circleLimit s (peak (s-j.val), j) =
    (factor (s-j.val) : ℂ) * (Real.pi : ℂ) ^ (s-j.val) := by
  have hh : 0 < s-j.val := Nat.sub_pos_of_lt j.isLt
  generalize hs : s - j.val = k at hh ⊢
  unfold circleLimit
  dsimp only
  rw [hs]
  rcases Nat.even_or_odd k with ⟨n, hn⟩|⟨n, hn⟩
  · rw [show k = 2*n by omega]
    have he : Even (2*n) := even_two_mul n
    simp only [peak, he, ite_true, Fin.val_one, one_ne_zero, ite_false, factor]
    rw [eta_ratio (by omega), zeta_even (by omega), Nat.mul_div_cancel_left _ (by decide)]
    push_cast
    ring
  · rw [hn]
    have ho : ¬ Even (2*n+1) := by rintro ⟨m, hm⟩; omega
    simp only [peak, ho, ite_false, Fin.val_zero, ite_true, factor, beta_odd,
      show (2*n+1)/2 = n by omega]
    push_cast
    rfl

/-- The two coordinates exhaust a pair, in either order. -/
theorem split_pair {F : Type} [AddCommMonoid F] (k : ℕ) (a : Fin 2 → F) :
    ∑ t, a t = a (peak k) + a (side k) := by
  by_cases h : Even k <;> simp [peak, side, h, Fin.sum_univ_two, add_comm]

/-- The harmonic term is absorbed at a single slot of the circular row. -/
theorem harmonic_slot {s : ℕ} (hs : 1 < s) :
    ((ratio s)⁻¹ : ℚ) * circleLimit s (1, ⟨0, by omega⟩) = riemannZeta s := by
  have h : (ratio s : ℂ) ≠ 0 := by exact_mod_cast ratio_ne_zero hs
  simp only [circleLimit, Fin.val_one, one_ne_zero, ite_false, Nat.sub_zero,
    eta_ratio hs, Rat.cast_inv, inv_mul_cancel_left₀ h]

end OddZeta.V3.Quotient.EulerWindow

#lint+ docBlameThm
