module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixSeriesOracle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixRootOracle · v3.0.0

An explicit rational approximation to the nonnegative square root
of a rational number using only integer root and floor.
-/

@[expose] public section

section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Oracle

/-- Integer square root after scaling by k squared. -/
def root (q : ℚ) (k : ℕ) : ℚ :=
  (Nat.sqrt ⌊q*(k:ℚ)^2⌋₊:ℚ)/k

/-- Flooring and the integer square root together incur at most 1/k
absolute error, with no lower bound required on the positive argument. -/
theorem root_error {q : ℚ} {k : ℕ} (hq : 0 ≤ q) (hk : 0 < k) :
    |Real.sqrt q - root q k| ≤ 1/(k:ℝ) := by
  let N := ⌊q*(k:ℚ)^2⌋₊
  let b := Nat.sqrt N
  have hn : (N:ℚ) ≤ q*(k:ℚ)^2 := Nat.floor_le (by positivity)
  have hn' : q*(k:ℚ)^2 < (N:ℚ)+1 := Nat.lt_floor_add_one _
  have hb : (b:ℚ)^2 ≤ (N:ℚ) := by exact_mod_cast Nat.sqrt_le' N
  have hb' : (N:ℚ)+1 ≤ ((b:ℚ)+1)^2 := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_succ_sqrt' N)
  have hl : (b:ℝ)^2 ≤ (q:ℝ)*(k:ℝ)^2 := by exact_mod_cast hb.trans hn
  have hu : (q:ℝ)*(k:ℝ)^2 < ((b:ℝ)+1)^2 := by exact_mod_cast hn'.trans_le hb'
  have he : (Real.sqrt q * (k:ℝ))^2 = (q:ℝ)*(k:ℝ)^2 := by
    rw [mul_pow,Real.sq_sqrt (by exact_mod_cast hq)]
  have hl' : (b:ℝ) ≤ Real.sqrt q * k :=
    le_of_sq_le_sq (hl.trans_eq he.symm) (by positivity)
  have hu' : Real.sqrt q * k ≤ (b:ℝ)+1 :=
    le_of_sq_le_sq (he.le.trans hu.le) (by positivity)
  change |Real.sqrt q - (((b:ℚ)/k:ℚ):ℝ)| ≤ _
  rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,
    abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr hl')),
    sub_le_iff_le_add,← add_div,le_div_iff₀ (by positivity),add_comm]
  exact hu'

end Oracle

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
