module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightPeriods
public import OddZeta.V3.GammaWeightTelescoping
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Laurent powers of complete beta values recover the normalized Gamma periods · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical

variable {N : ℕ}

/-- The product over all numerator slots is the N-th power of the first Gamma value. -/
theorem all_beta (hN : 0 < N) :
    ∏ j : Num N, beta j = Complex.Gamma (1 / N) ^ N := by
  change ∏ j : Num N, term N j.val = _
  rw [prod_coe_sort,beta_prefix hN hN,div_self (Nat.cast_ne_zero.mpr hN.ne' : (N : ℂ) ≠ 0),
    Complex.Gamma_one,div_one]

/-- The denominator of the Laurent expression comes from the shorter interval. -/
theorem initial_beta (a : Num N) :
    ∏ j : Num N, (if j.val < a.val then beta j else 1) =
      Complex.Gamma (1 / N) ^ a.val / gamma a := by
  change ∏ j : Num N,(if j.val < a.val then term N j.val else 1) = _
  rw [prod_coe_sort (Ico 1 N) (fun j ↦ if j < a.val then term N j else 1),
    ← prod_filter,cut,beta_prefix ((pos a).trans (lt a)) (pos a)]
  rfl

/-- Separate the positive and negative exponents before multiplying the slots. -/
theorem beta_exponent (a j : Num N) :
    beta j ^ exponent a j =
      beta j ^ (2 * a.val) / (if j.val < a.val then beta j else 1) ^ (2*N) := by
  unfold exponent
  rw [zpow_sub₀ (beta_ne_zero j)]
  rw [show 2 * (a.val : ℤ) = ((2 * a.val : ℕ) : ℤ) by simp,
    show 2 * (N : ℤ) = ((2 * N : ℕ) : ℤ) by simp,zpow_natCast]
  split_ifs
  · rw [zpow_natCast]
  · rw [zpow_zero,one_pow]

/-- The Laurent monomial has no scalar loss before its final Tate normalization. -/
theorem beta_monomial (a : Num N) :
    ∏ j : Num N, beta j ^ exponent a j = gamma a ^ (2*N) := by
  have hN := (pos a).trans (lt a)
  have h1 := fraction_pos (show 0 < 1 from Nat.one_pos) hN
  rw [Nat.cast_one] at h1
  have hn := Complex.Gamma_ne_zero_of_re_pos h1
  simp_rw [beta_exponent]
  rw [prod_div_distrib,prod_pow,prod_pow,all_beta hN,initial_beta,div_pow,
    ← pow_mul,← pow_mul,show N * (2 * a.val) = a.val * (2 * N) by ring,
    div_div_eq_mul_div,mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]

/-- The normalized Gamma period as an actual Laurent monomial, with the
same integral exponents as in the conjugate Hodge-weight computation. -/
theorem Y_eq (a : Num N) :
    Y a = (∏ j : Num N, beta j ^ exponent a j) / tau ^ N := by
  rw [Y,beta_monomial]

end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
