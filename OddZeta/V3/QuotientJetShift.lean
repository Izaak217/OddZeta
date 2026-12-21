module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientCircleJets
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientJetShift · v3.0.0

Uniform quotients §5. A change of origin and step on polynomial jets.
Writing the selecting row in the forward variable gives X^N W(X^h)
after inversion on the circle. The shifted Euler operator θ−N
extracts its j-th moment with multiplier a^N h^j.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction

open Polynomial Finset

variable {F : Type*} [Field F]

open Minor

variable {s m j h N : ℕ} {a : F}

/-- Shifted Euler operator. -/
def shifted (F : Type*) [Field F] (N : ℕ) : Module.End F F[X] :=
  theta F - (N : F) • LinearMap.id

/-- Identification with the coefficientwise trimming operator. -/
theorem shifted_apply (N : ℕ) (P : F[X]) : shifted F N P = trim N P := by
  change X * derivative P - (N : F) • P = _
  rw [trim, smul_eq_C_mul]

/-- On monomials the eigenvalue is k−N. -/
theorem shifted_monomial (N k j : ℕ) :
    (shifted F N ^ j) (X ^ k) = ((k : F) - N) ^ j • (X ^ k : F[X]) := by
  have he : shifted F N (X ^ k) = ((k : F) - N) • (X ^ k : F[X]) := by
    have ht := theta_pow (F := F) k 1
    rw [pow_one, pow_one] at ht
    change theta F (X ^ k) - (N : F) • (X ^ k : F[X]) = _
    rw [ht, sub_smul]
  induction j with
  | zero => rw [pow_zero, pow_zero, one_apply_eq_self, one_smul]
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, he, smul_smul, pow_succ]

/-- A shifted coordinate at a fixed node. -/
def shiftedJet (a : F) (N j : ℕ) : F[X] →ₗ[F] F :=
  (leval a).comp (shifted F N ^ j)

/-- Zeroth shifted jet is evaluation. -/
theorem shiftedJet_zero (a : F) (N : ℕ) (P : F[X]) : shiftedJet a N 0 P = P.eval a := by
  rw [shiftedJet, pow_zero, LinearMap.comp_apply, one_apply_eq_self]
  rfl

/-- The unshifted case. -/
theorem shiftedJet_unshifted (a : F) (j : ℕ) : shiftedJet a 0 j = jet a j := by
  simp [shiftedJet, shifted, jet]

/-- Exact polynomial dependence of the shifted jet on the origin. -/
theorem shiftedJet_sum (a : F) (N j : ℕ) (P : F[X]) :
    shiftedJet a N j P =
      ∑ k ∈ range (P.natDegree + 1), ((k : F) - N) ^ j * (P.coeff k * a ^ k) := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [map_sum]
  apply sum_congr rfl
  intro k _
  rw [C_mul', map_smul, shiftedJet, LinearMap.comp_apply, shifted_monomial, map_smul]
  change _ * (_ * (X ^ k : F[X]).eval a) = _
  rw [eval_pow, eval_X]
  ring

/-- Undoing the power substitution on jets. The identity includes steps
divisible by the residual characteristic. -/
theorem shiftedJet_comp (a : F) (N j h : ℕ) (P : F[X]) :
    shiftedJet a N j (X ^ N * P.comp (X ^ h)) =
      a ^ N * (h : F) ^ j * jet (a ^ h) j P := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    rw [add_comp, mul_add, map_add, hp, hq, map_add, mul_add]
  | monomial k c =>
    rw [monomial_comp, ← pow_mul, mul_left_comm, ← pow_add,
      ← C_mul_X_pow_eq_monomial, C_mul', C_mul', map_smul, map_smul, shiftedJet, jet,
      LinearMap.comp_apply, LinearMap.comp_apply, shifted_monomial, theta_pow, map_smul, map_smul]
    simp only [smul_eq_mul]
    change c * (_ * (X ^ (N + h * k) : F[X]).eval a) =
      _ * (c * (_ * (X ^ k : F[X]).eval (a ^ h)))
    rw [eval_pow, eval_X, eval_pow, eval_X, Nat.cast_add, Nat.cast_mul, add_sub_cancel_left,
      mul_pow, pow_add, pow_mul]
    ring

/-- Each shifted Euler operator lowers vanishing order by at most one. -/
theorem shifted_dvd {P D : F[X]} (hp : D ^ m ∣ P) (N j : ℕ) :
    D ^ (m - j) ∣ (shifted F N ^ j) P := by
  induction j with
  | zero => simpa using hp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, shifted_apply, ← Nat.sub_sub]
    exact trim_dvd ih N

/-- A shifted jet still depends only on the class modulo the circle power. -/
theorem shiftedJet_congr (ha : a ^ 2 = -1) {P Q : F[X]}
    (hp : circle F m ∣ P - Q) (hj : j < m) (N : ℕ) :
    shiftedJet a N j P = shiftedJet a N j Q := by
  rw [← sub_eq_zero, ← map_sub, shiftedJet, LinearMap.comp_apply]
  change ((shifted F N ^ j) (P - Q)).eval a = 0
  have hdiv := (dvd_pow_self (X ^ 2 - C (-1 : F)) (show m - j ≠ 0 by omega)).trans
    (shifted_dvd hp N j)
  obtain ⟨R, hr⟩ := hdiv
  rw [hr, eval_mul, eval_sub, eval_pow, eval_X, eval_C, ha, sub_self, zero_mul]

/-- At the last layer, every shift contributes the same scalar. -/
theorem shiftedJet_last (ha : a ^ 2 = -1) (m N : ℕ) (B : F[X]) :
    shiftedJet a N m (circle F m * B) =
      (-2 : F) ^ m * (m.factorial : F) * B.eval a := by
  induction m generalizing B with
  | zero => simp [circle, shiftedJet_zero]
  | succ m ih =>
    let D : F[X] := X ^ 2 - C (-1)
    have he : shifted F N (circle F (m+1) * B) =
        circle F m * (C ((m+1 : ℕ) : F) * (X * derivative D) * B + D * shifted F N B) := by
      change shifted F N (D ^ (m+1) * B) = D ^ m * _
      rw [shifted_apply, shifted_apply, trim, trim, derivative_mul, derivative_pow,
        Nat.add_sub_cancel, pow_succ]
      ring
    have hd : D.eval a = 0 := by unfold D; rw [eval_sub, eval_pow, eval_X, eval_C, ha, sub_self]
    have hd' : (X * derivative D).eval a = -2 := by
      unfold D
      rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow, mul_left_comm,
        ← pow_succ', eval_mul, eval_C, eval_pow, eval_X]
      norm_num [ha]
    rw [show shiftedJet a N (m+1) (circle F (m+1) * B) =
        shiftedJet a N m (shifted F N (circle F (m+1) * B)) by
          rw [shiftedJet, pow_succ]; rfl, he, ih, eval_add, eval_mul, eval_mul, eval_C,
        hd', eval_mul, hd, zero_mul, add_zero, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    ring

end OddZeta.V3.Quotient.Obstruction

#lint+ docBlameThm
