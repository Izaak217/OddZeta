module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Nonvanishing and the beta product on a full interval · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical

variable {N : ℕ}

/-- Every positive numerator gives a point in the half-plane of absolute
convergence of Euler's integral. -/
theorem fraction_pos {a : ℕ} (ha : 0 < a) (hN : 0 < N) :
    0 < ((a : ℂ) / N).re := by
  rw [← Complex.ofReal_natCast,← Complex.ofReal_natCast,← Complex.ofReal_div,
    Complex.ofReal_re]
  positivity

/-- None of the Gamma periods vanishes. -/
theorem gamma_ne_zero (a : Num N) : gamma a ≠ 0 :=
  Complex.Gamma_ne_zero_of_re_pos (fraction_pos (pos a) ((pos a).trans (lt a)))

/-- The normalized period is nonzero, including the half-integer case. -/
theorem Y_ne_zero (a : Num N) : Y a ≠ 0 :=
  div_ne_zero (pow_ne_zero _ (gamma_ne_zero a)) (pow_ne_zero _ tau_ne)

/-- Beta periods indexed by natural numbers for the products on initial intervals. -/
def term (N j : ℕ) : ℂ := Complex.betaIntegral (1 / N) ((j : ℂ) / N)

/-- The beta step for two successive Gamma periods. -/
theorem term_eq (hN : 0 < N) {j : ℕ} (hj : 0 < j) :
    term N j = Complex.Gamma (1 / N) * Complex.Gamma ((j : ℂ) / N) /
      Complex.Gamma (((j + 1 : ℕ) : ℂ) / N) := by
  have h1 := fraction_pos (show 0 < 1 from Nat.one_pos) hN
  rw [Nat.cast_one] at h1
  rw [term, Complex.betaIntegral_eq_Gamma_mul_div _ _ h1 (fraction_pos hj hN),
    Nat.cast_add,Nat.cast_one,add_comm (j : ℂ),add_div]

/-- All complete beta periods are nonzero. -/
theorem beta_ne_zero (j : Num N) : beta j ≠ 0 := by
  have hN := (pos j).trans (lt j)
  have h1 := fraction_pos (show 0 < 1 from Nat.one_pos) hN
  rw [Nat.cast_one] at h1
  change term N j.val ≠ 0
  rw [term_eq hN (pos j)]
  exact div_ne_zero (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos h1) (gamma_ne_zero j))
    (Complex.Gamma_ne_zero_of_re_pos (fraction_pos (Nat.succ_pos _) hN))

/-- The complete beta product telescopes, with both ends given explicitly. -/
theorem beta_prefix (hN : 0 < N) {k : ℕ} (hk : 0 < k) :
    (∏ j ∈ Ico 1 k, term N j) =
      Complex.Gamma (1 / N) ^ k / Complex.Gamma ((k : ℂ) / N) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h1 := fraction_pos (show 0 < 1 from Nat.one_pos) hN
    rw [Nat.cast_one] at h1
    rw [Ico_self,prod_empty,pow_one,Nat.cast_one,div_self
      (Complex.Gamma_ne_zero_of_re_pos h1)]
  | succ k hk ih =>
    rw [prod_Ico_succ_top hk,ih,term_eq hN hk,pow_succ]
    have hn := Complex.Gamma_ne_zero_of_re_pos (fraction_pos hk hN)
    rw [div_mul_div_comm, ← mul_assoc,mul_comm (Complex.Gamma ((k : ℂ) / N)),
       mul_div_mul_right _ _ hn]

end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
