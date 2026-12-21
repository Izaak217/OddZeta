module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixMachine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixSeriesOracle · v3.0.0

Executable rational enclosures with an elementary uniform remainder
for series whose terms are bounded by reciprocal squares.
-/

@[expose] public section

section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Oracle

/-- Use a rational center with absolute error at most 1/(2d). -/
def around (a : ℕ → ℚ) : Enclosure := fun d =>
  (a d - 1/(2*d:ℚ),a d + 1/(2*d:ℚ))

/-- The center estimate implies both rational brackets. -/
theorem around_valid {x : ℝ} {a : ℕ → ℚ}
    (h : ∀ d : ℕ, 0 < d → |x - a d| ≤ 1/(2*d:ℝ)) :
    Brackets x (around a) := by
  intro d hd
  have he := abs_le.mp (h d hd)
  simp only [around,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_mul,
    Rat.cast_one,Rat.cast_ofNat,Rat.cast_natCast]
  refine ⟨by linarith,by linarith,?_⟩
  exact le_of_eq (by field_simp; ring)

/-- A computable enclosure from the first 4d terms. -/
def series (a : ℕ → ℚ) : Enclosure := around fun d => ∑ n ∈ range (4*d), a n

/-- The zeroth term may be arbitrarily large. -/
def Tail (a : ℕ → ℚ) : Prop := ∀ n : ℕ, 0 < n → |(a n:ℝ)| ≤ 1/(n:ℝ)^2

/-- A reciprocal-square tail has a telescoping majorant. -/
theorem telescopes {x : ℝ} (h : 1 ≤ x) : 1/x^2 ≤ 2/x - 2/(x+1) := by
  have hx := one_pos.trans_le h
  field_simp
  linarith

/-- The pointwise majorant gives a bound on the whole infinite remainder. -/
theorem Tail.remainder {a : ℕ → ℚ} (h : Tail a) {m : ℕ} (hm : 0 < m) :
    |∑' n : ℕ, (a (n+m):ℝ)| ≤ 2/(m:ℝ) := by
  have hs : Summable fun n : ℕ => (a (n+m):ℝ) := by
    apply Summable.of_norm_bounded ((summable_nat_add_iff m).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)))
    intro n
    rw [Real.norm_eq_abs]
    exact h _ (by omega)
  apply le_of_tendsto hs.hasSum.tendsto_sum_nat.abs
  filter_upwards with k
  let f (n : ℕ) := 2/((n+m:ℕ):ℝ)
  calc
    |∑ n ∈ range k, (a (n+m):ℝ)| ≤ ∑ n ∈ range k, |(a (n+m):ℝ)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ range k, (f n - f (n+1)) := by
      apply sum_le_sum
      intro n _
      have he : (1:ℝ) ≤ ((n+m:ℕ):ℝ) := by
        exact_mod_cast (by omega : 1 ≤ n+m)
      refine (h _ (by omega)).trans ?_
      simpa only [f,Nat.cast_add,Nat.cast_one,add_right_comm (n:ℝ) 1] using telescopes he
    _ ≤ 2/(m:ℝ) := by
      rw [sum_range_sub']
      simp only [f,zero_add]
      exact sub_le_self _ (by positivity)

/-- Correctness of the finite summation routine. -/
theorem Tail.brackets {a : ℕ → ℚ} (h : Tail a) :
    Brackets (∑' n : ℕ, (a n:ℝ)) (series a) := by
  have hs : Summable fun n : ℕ => (a n:ℝ) := by
    apply (summable_nat_add_iff 1).mp
    apply Summable.of_norm_bounded ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)))
    intro n
    rw [Real.norm_eq_abs]
    exact h _ (by omega)
  apply around_valid
  intro d hd
  rw [Rat.cast_sum,← hs.sum_add_tsum_nat_add (4*d),add_sub_cancel_left]
  convert h.remainder (by positivity : 0 < 4*d) using 1
  push_cast
  field_simp
  ring

end Oracle

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
