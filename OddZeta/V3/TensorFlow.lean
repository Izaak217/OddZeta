module

import Batteries.Tactic.Lint
public import OddZeta.V3.TensorDerivation
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Extracting and integrating first steps by polynomial identities · v3.0.0

Only polynomial interpolation on infinitely many powers and the product
rule on finite column expressions are used. No topological density of a
dyadic subgroup in the complex points is required.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.TensorRow

open Polynomial

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- Evaluation of a family of polynomial column readings at one parameter. -/
theorem specialize (P : V → K[X]) (t : K) (f : Module.Dual K V)
    (h : ∀ v, (P v).eval t = f v) (p : MvPolynomial V K) :
    (MvPolynomial.aeval P p).eval t = MvPolynomial.aeval f p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, eval_mul, hp, MvPolynomial.aeval_X, h, map_mul, MvPolynomial.aeval_X]

/-- First derivative for each finite tensor column at the identity parameter. -/
theorem linear_term (P : V → K[X]) (f : Module.Dual K V) (M : Module.End K V)
    (h : ∀ v, (P v).eval 0 = f v) (hd : ∀ v, (derivative (P v)).eval 0 = f (M v))
    (p : MvPolynomial V K) :
    (derivative (MvPolynomial.aeval P p)).eval 0 = MvPolynomial.aeval f (D M p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, MvPolynomial.aeval_X, derivative_mul, Polynomial.eval_add, eval_mul, eval_mul, hp,
      h, hd, specialize P 0 f h, D_mul, D_X, map_add, map_mul, map_mul,
      MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    ring

variable {S : Set (Module.Dual K V)} {M : Module.End K V}

/-- Infinitely many parameter values in the arithmetic orbit suffice. -/
theorem extract {U : Set K} (hu : U.Infinite)
    (hp : ∀ f ∈ S, ∃ P : V → K[X], (∀ v, (P v).eval 0 = f v) ∧
      (∀ v, (derivative (P v)).eval 0 = f (M v)) ∧
      ∀ t ∈ U, ∃ y ∈ S, ∀ v, (P v).eval t = y v) :
    M ∈ stable S := by
  intro p hz f hf
  obtain ⟨P, h, hd, hm⟩ := hp f hf
  have he : MvPolynomial.aeval P p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply hu.mono
    intro t ht
    obtain ⟨y, hy, hg⟩ := hm t ht
    exact (specialize P t y hg p).trans (hz y hy)
  rw [← linear_term P f M h hd, he, map_zero, eval_zero]

/-- The differential equation for the translated row, on any product of
columns and hence on every polynomial. -/
theorem integrate_rule (P : V → K[X]) (hd : ∀ v, derivative (P v) = P (M v))
    (p : MvPolynomial V K) :
    derivative (MvPolynomial.aeval P p) = MvPolynomial.aeval P (D M p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, MvPolynomial.aeval_X, derivative_mul, hp, hd, D_mul, D_X, map_add,
      map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    ring

/-- A square-zero operator preserving the finite relations gives actual
translated rows satisfying all the same relations in characteristic zero. -/
theorem move [CharZero K] (hm : M ∈ stable S) (hz : M*M = 0) {f : Module.Dual K V}
    (hf : f ∈ envelope S) (t : K) :
    f + t • f.comp M ∈ envelope S := by
  let P : V → K[X] := fun v => C (f v) + X * C (f (M v))
  have h0 (v : V) : (P v).eval 0 = f v := by simp [P]
  have hd (v : V) : derivative (P v) = P (M v) := by
    have he : M (M v) = 0 := by rw [← mul_apply_eq_comp, hz]; rfl
    simp [P, he]
  have hc (n : ℕ) (q : MvPolynomial V K) (hq : Vanishes S q) :
      (MvPolynomial.aeval P q).coeff n = 0 := by
    induction n generalizing q with
    | zero => rw [coeff_zero_eq_eval_zero, specialize P 0 f h0, hf q hq]
    | succ n ih =>
      have he := ih (D M q) (hm q hq)
      rw [← integrate_rule P hd, coeff_derivative] at he
      exact (mul_eq_zero.mp he).resolve_right (by exact_mod_cast Nat.succ_ne_zero n)
  intro p hp
  have he : MvPolynomial.aeval P p = 0 := by
    ext n
    rw [hc n p hp, coeff_zero]
  rw [← specialize P t (f + t • f.comp M) (fun v => by simp [P]; exact mul_comm _ _), he, eval_zero]

end OddZeta.V3.TensorRow

#lint+ docBlameThm
