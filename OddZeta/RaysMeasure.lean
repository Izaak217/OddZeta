module

import Batteries.Tactic.Lint
public import OddZeta.RaysFiniteType
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysMeasure · v0.3.1

The fixed-degree consequence of Waldschmidt, Corollary 3.7, used
in §8.3 and Appendix A. The external estimate is a named proposition.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym

open Filter Finset Curve Topology


/-- External input at log 2. A fixed degree allows uniform constants
for every nonzero integral polynomial up to the given height. -/
def LogTwoMeasure : Prop :=
  ∀ d : ℕ, ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ P : Polynomial ℤ,
    P ≠ 0 → P.natDegree ≤ d → ∀ H : ℝ, 16 ≤ H →
    (∀ n, |(P.coeff n:ℝ)| ≤ H) →
    1 ≤ C * H^a * |P.eval₂ (Int.castRingHom ℝ) (Real.log 2)|

/-- A rescaled version for all heights at least one and an exponent
at least one, with constants that still depend only on the degree. -/
theorem LogTwoMeasure.uniform (h : LogTwoMeasure) (d : ℕ) :
    ∃ C a : ℝ, 0 < C ∧ 1 ≤ a ∧ ∀ P : Polynomial ℤ,
      P ≠ 0 → P.natDegree ≤ d → ∀ H : ℝ, 1 ≤ H →
      (∀ n, |(P.coeff n:ℝ)| ≤ H) →
      1 ≤ C * H^a * |P.eval₂ (Int.castRingHom ℝ) (Real.log 2)| := by
  obtain ⟨C,a,hC,ha,he⟩ := h d
  refine ⟨C*16^a,max 1 a,by positivity,le_max_left _ _,?_⟩
  intro P hn hd H hH hb
  have hp := zero_lt_one.trans_le hH
  have ht := he P hn hd (16*H) (by linarith) (fun i => (hb i).trans (by linarith))
  rw [Real.mul_rpow (by norm_num) hp.le,← mul_assoc] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH (le_max_right _ _))
      (by positivity)) (abs_nonneg _))

end OddZeta.Asym
end

#lint+ docBlameThm
