module

import Batteries.Tactic.Lint
public import OddZeta.GraphSieveReal
public import OddZeta.RaysControl
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysTransition · v0.3.1

Uniformly absorb integer endpoint changes in the finite-type count.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Filter Finset Curve Topology


open Asym Real


/-- The one-boundary-layer floor controls both endpoint perturbations
without adding an absolute constant to the claimed discrepancy. -/
theorem endpoint_cost {M N V V' Z Z' U B ω : ℝ} {L : ℕ}
    (hL : 0 < L) (hU : 0 ≤ U) (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hV' : V ≤ V') (hd : V' ≤ V+1) (hZ : 1 ≤ Z) (hZ' : Z ≤ Z')
    (hw : 0 ≤ ω) (hw' : ω ≤ 1) (hf : 1 ≤ 2*U*V/L)
    (he : |M-N| ≤ 2) (hn : |N-ω*V| * L ≤ B*V*Z) :
    |M-ω*V'| * L ≤ (B+6*U)*V'*Z' := by
  have hz := (zero_lt_one.trans_le hZ).le
  have ht : |ω*V-ω*V'| ≤ 1 := by
    rw [← mul_sub,abs_mul,abs_of_nonneg hw]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw').trans (abs_le.mpr (by constructor <;> linarith))
  have hm : |M-ω*V'| ≤ 3 + |N-ω*V| := by
    linarith only [abs_sub_le M N (ω*V'),abs_sub_le N (ω*V) (ω*V'),he,ht]
  have hp := (le_div_iff₀ (by positivity : (0:ℝ) < L)).mp hf
  have hs : |M-ω*V'| * L ≤ (B+6*U)*V*Z := by
    linarith only [hn,hp,mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg L),
      le_mul_of_one_le_right (show 0 ≤ U*V by positivity) hZ]
  exact hs.trans (mul_le_mul (mul_le_mul_of_nonneg_left hV' (by positivity))
    hZ' hz (mul_nonneg (by positivity) (hV.trans hV')))

/-- A polynomial bound on the varying prime product stays polynomial
after taking the integer part of a large real scale. -/
theorem endpoint_height {A X : ℝ} {n : ℕ} (hA : 0 ≤ A) (hx : 0 ≤ X)
    (hn : 2 ≤ (n:ℝ)) (hr : X < n+1) :
    X^A ≤ (n:ℝ)^(2*A) := by
  have hh : X ≤ (n:ℝ)^2 := by nlinarith
  have ht := Real.rpow_le_rpow hx hh hA
  rw [Real.rpow_mul (Nat.cast_nonneg n),Real.rpow_two]
  exact ht

end OddZeta.GraphSieve
end

#lint+ docBlameThm
