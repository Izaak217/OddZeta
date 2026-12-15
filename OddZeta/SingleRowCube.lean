module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! # OddZeta.SingleRowCube · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

/-- Positive real cube-root scale used in the spacing and mean bounds. -/
noncomputable def cube (x : ℝ) : ℝ := x^((1:ℝ)/3)

/-- Cubing recovers the argument on the nonnegative half-line. -/
theorem cube_pow {x : ℝ} (hx : 0 ≤ x) : (cube x)^3=x := by
  rw [cube,← Real.rpow_mul_natCast hx]
  norm_num

/-- The cube root is positive on positive arguments. -/
theorem cube_pos {x : ℝ} (hx : 0 < x) : 0 < cube x := Real.rpow_pos_of_pos hx _

/-- Monotonicity on the nonnegative half-line. -/
theorem cube_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : cube x ≤ cube y :=
  Real.rpow_le_rpow hx h (by norm_num)

/-- Comparison against one. -/
theorem cube_one {x : ℝ} (hx : 1 ≤ x) : 1 ≤ cube x :=
  Real.one_le_rpow hx (by norm_num)

/-- Product rule for nonnegative arguments. -/
theorem cube_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    cube (x*y) = cube x*cube y := Real.mul_rpow hx hy

/-- The square of the cube root is the two-thirds power. -/
theorem cube_sq {x : ℝ} (hx : 0 ≤ x) : (cube x)^2=x^((2:ℝ)/3) := by
  rw [cube,← Real.rpow_mul_natCast hx]
  norm_num

/-- The cube-root floor is within a factor two of the real scale. -/
theorem cube_floor {x : ℝ} (hx : 1 ≤ x) :
    let H := ⌊cube x⌋₊
    0 < H ∧ (H:ℝ) ≤ cube x ∧ cube x ≤ 2*H ∧ (H:ℝ)^3 ≤ x := by
  have hc := cube_one hx
  have hp : 0 ≤ cube x := by linarith
  have hh : 0 < ⌊cube x⌋₊ := Nat.floor_pos.mpr hc
  have hl := Nat.floor_le hp
  have ht : (1:ℝ) ≤ ⌊cube x⌋₊ := by exact_mod_cast hh
  refine ⟨hh,hl,by linarith [Nat.lt_floor_add_one (cube x)],?_⟩
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hl 3).trans_eq (cube_pow (by linarith))

/-- The cube-root threshold lies strictly below the half-digit cutoff. -/
theorem cube_small {p : ℕ} (h : 13<p) : 2*⌊cube p⌋₊+1 < p := by
  obtain ⟨_,_,_,he⟩ := cube_floor (by exact_mod_cast (show 1 ≤ p by omega) : (1:ℝ) ≤ p)
  let H := ⌊cube p⌋₊
  have hg : H^3 ≤ p := by exact_mod_cast he
  change 2*H+1 < p
  by_cases h₀ : H ≤ 2
  · omega
  have ht : 3 ≤ H := by omega
  have h₁ := Nat.mul_le_mul ht (Nat.pow_le_pow_left ht 2)
  rw [← pow_succ'] at h₁
  nlinarith [Nat.mul_le_mul_left H (Nat.pow_le_pow_left ht 2)]

end OddZeta.SingleRow

#lint+ docBlameThm

