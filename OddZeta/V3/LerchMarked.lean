module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchBenchmark
public import OddZeta.V3.LadderBrackets
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The marked cubic graph and its higher half-argument movements · v3.0.0

The comparison identities are numerical. The action and bracket computations work
over the arithmetic coefficient field as well. Identifying the two realizations is a
separate input to the fixed-line presentation.
-/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

namespace Half

/-- Passing from the actual series at 1/2 to the ordinary whole-shift value doubles it. -/
theorem normalize (k : ℕ) :
    2 * li (2 : ℂ)⁻¹ k = dirichlet (1 : DirichletCharacter ℂ 1) 2 k 1 := by
  rw [dirichlet_one, Nat.cast_ofNat, li_eq_mul_phi,
    mul_inv_cancel_left₀ (by norm_num : (2 : ℂ) ≠ 0)]

/-- The first entry of the marked half ladder. -/
theorem one : li (2 : ℂ)⁻¹ 1 = Real.log 2 := by
  have h := normalize 1
  rw [dirichlet_one_log (by norm_num), Nat.cast_ofNat, Nat.cast_ofNat,
    show (2 : ℝ) / (2 - 1) = 2 by norm_num] at h
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h

/-- The row-two correction is exactly one forty-eighth of the Tate square. -/
theorem two :
    li (2 : ℂ)⁻¹ 2 + tau ^ 2 / 48 = -(Real.log 2 : ℂ) ^ 2 / 2 := by
  have h := normalize 2
  rw [dirichlet_two_two] at h
  push_cast at h
  rw [tau]
  linear_combination (1 / 2 : ℂ) * h +
    ((Real.pi : ℂ) ^ 2 / 12) * Complex.I_sq

/-- The marked cubic has a pure 7/8 multiple of the zeta coordinate. -/
theorem three :
    li (2 : ℂ)⁻¹ 3 + tau ^ 2 * (-(Real.log 2 : ℂ)) / 48 =
      (Real.log 2 : ℂ) ^ 3 / 6 + (7 / 8 : ℂ) * riemannZeta 3 := by
  have h := normalize 3
  rw [dirichlet_two_three] at h
  rw [tau]
  linear_combination (1 / 2 : ℂ) * h -
    ((Real.pi : ℂ) ^ 2 * Real.log 2 / 12) * Complex.I_sq

variable {K : Type} [Field K]

/-- Matrix (4) on column vectors. The powers of the Tate multiplier are retained on
every positive row. -/
def act (t b c : K) (x : Fin 4 → K) : Fin 4 → K :=
  ![x 0 + b * x 1 - b ^ 2 / 2 * x 2 + (b ^ 3 / 6 + 7 / 8 * c) * x 3,
    t * x 1 - t * b * x 2 + t * b ^ 2 / 2 * x 3,
    t ^ 2 * x 2 - t ^ 2 * b * x 3, t ^ 3 * x 3]

/-- The exact semidirect product law, before restricting to the cyclotomic kernel. -/
theorem act_mul [CharZero K] (t b c u d e : K) (x : Fin 4 → K) :
    act t b c (act u d e x) = act (t * u) (b * u + d) (c * u ^ 3 + e) x := by
  funext i
  fin_cases i <;> norm_num [act] <;> ring

/-- The marked cubic block restricts to a commutative action on the kernel. -/
theorem act_comm [CharZero K] (b c d e : K) (x : Fin 4 → K) :
    act 1 b c (act 1 d e x) = act 1 d e (act 1 b c x) := by
  rw [act_mul, act_mul]
  simp only [one_pow, mul_one, add_comm b d, add_comm c e]

/-- The first three analytic entries match the entire unit row with the specified
rational Betti modification. -/
theorem top_row (x : Fin 4 → ℂ) :
    act tau (Real.log 2) (riemannZeta 3) x 0 =
      x 0 + li (2 : ℂ)⁻¹ 1 * x 1 + li (2 : ℂ)⁻¹ 2 * x 2 + li (2 : ℂ)⁻¹ 3 * x 3 +
        (tau ^ 2 * x 2 - tau ^ 2 * Real.log 2 * x 3) / 48 := by
  simp only [act, Matrix.cons_val_zero, one]
  linear_combination -(x 2) * two - (x 3) * three

/-- Varying only the cubic coordinate changes precisely its unit-row coefficient. -/
theorem act_cubic (t b c d : K) (x : Fin 4 → K) :
    act t b (c + d) x 0 - act t b c x 0 = 7 / 8 * d * x 3 := by
  simp only [act, Matrix.cons_val_zero]
  ring

/-- Start with the homogeneous cubic entry and bracket repeatedly on the right
with a logarithmic generator whose positive step is minus one. -/
def raised (n : ℕ) (a : K) : ℕ → Ladder.Op K
  | 0 => Ladder.point n 3 (7 / 8)
  | r + 1 => Ladder.comm (raised n a r) (Ladder.step n a (-1))

/-- At every ambient height the whole operator is concentrated in the stated column. -/
theorem raised_eq (n : ℕ) (a : K) (r : ℕ) :
    raised n a r = Ladder.point n (3 + r) (7 / 8 * (-1) ^ r) := by
  induction r with
  | zero => simp [raised]
  | succ r ih =>
    rw [raised, ih, Ladder.comm_point _ _ (by omega), pow_succ, mul_assoc, Nat.add_assoc]

/-- Normalization for the whole-shift Lerch value, where the cubic coefficient doubles. -/
def increment (K : Type) [Field K] (k : ℕ) : K := 7 / 4 * (-1) ^ (k - 3)

/-- The marked class supplies a nonzero entry at every height from four onward. -/
theorem increment_ne_zero [CharZero K] (k : ℕ) : increment K k ≠ 0 := by
  unfold increment
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))

/-- The extra Lerch coefficient is exactly twice the iterated half-ladder entry. -/
theorem raised_entry [CharZero K] (k : ℕ) (hk : 4 ≤ k) (a : K) (x : ℕ → K) :
    2 * raised k a (k - 3) x 0 = increment K k * x k := by
  rw [raised_eq, show 3 + (k - 3) = k by omega]
  simp only [Ladder.point, LinearMap.coe_mk, AddHom.coe_mk, le_refl, and_self, ite_true,
    increment]
  ring

end Half

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
