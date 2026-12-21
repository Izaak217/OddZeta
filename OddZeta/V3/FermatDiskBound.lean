module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Padics.MahlerBasis
public import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-! # The first term of the Fermat disk primitive · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.FermatDisk

/-- An archimedean estimate for the size of an inverse integer in the disk. -/
theorem inverse_bound (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 0 < m) :
    ‖(m : ℚ_[p])‖⁻¹ ≤ (m : ℝ) := by
  have hn : (m : ℚ_[p]) ≠ 0 := by exact_mod_cast hm.ne'
  rw [Padic.norm_eq_zpow_neg_valuation hn,Padic.valuation_natCast,zpow_neg,inv_inv,zpow_natCast]
  exact_mod_cast Nat.le_of_dvd hm (pow_multiplicity_dvd p m)

/-- A single geometric majorant valid at every positive index. -/
theorem size_bound {a q n : ℕ} (ha : a < q) (hn : 1 ≤ n) :
    a + q*n ≤ (2*q)^n := by
  induction n, hn using Nat.le_induction with
  | base => rw [pow_one]; omega
  | succ n hn ih =>
    have hj : q ≤ (2*q)^n := by
      have := Nat.mul_le_mul_left q hn
      omega
    have hq : 1 ≤ q := by omega
    rw [pow_succ, Nat.mul_succ]
    calc
      _ ≤ (2*q)^n + (2*q)^n := by omega
      _ = (2*q)^n * 2 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

variable {p a q : ℕ} [Fact p.Prime]

/-- After removing the nonzero initial factor of the abelian integral
the remaining series has coefficients in the ground local field. -/
def summand (q a : ℕ) (t : ℚ_[p]) (z : ℤ_[p]) (n : ℕ) : ℚ_[p] :=
  (Ring.choose z n : ℤ_[p]) * (-t)^n / ((a+q*n : ℕ) : ℚ_[p])

/-- The bound gives both convergence and strict dominance of term zero. -/
theorem coefficient_bound (ha : 0 < a) (haq : a < q) {t : ℚ_[p]}
    (ht : ‖t‖ ≤ (p : ℝ)⁻¹) (z : ℤ_[p]) {n : ℕ} (hn : 1 ≤ n) :
    ‖summand q a t z n‖ ≤ ((2*(q:ℝ))/p)^n := by
  have he : (a+q*n : ℕ) ≤ (2*q)^n := size_bound haq hn
  have hd : ‖((a+q*n : ℕ) : ℚ_[p])‖⁻¹ ≤ (2*(q:ℝ))^n :=
    (inverse_bound p (m := a+q*n) (by omega)).trans (by exact_mod_cast he)
  have hk : ‖((Ring.choose z n : ℤ_[p]) : ℚ_[p])‖ ≤ 1 := (Ring.choose z n).property
  unfold summand
  rw [norm_div, norm_mul, norm_pow, norm_neg, div_eq_mul_inv]
  calc
    _ ≤ (1 * ((p:ℝ)⁻¹)^n) * (2*(q:ℝ))^n := by gcongr
    _ = _ := by rw [one_mul, mul_comm, div_eq_mul_inv, ← mul_pow]

end OddZeta.V3.FermatDisk

#lint+ docBlameThm
