module

import Batteries.Tactic.Lint
public import OddZeta.V3.TensorFlow

import Mathlib.Tactic.Ring

/-! # Polynomial motion for an arbitrary nilpotent first or higher jump · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.TensorRow


open Polynomial

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- The finite exponential is taken on the initial direct sum of columns. -/
def orbitPoly (M : Module.End K V) (f : Module.Dual K V) (d : ℕ) (v : V) : K[X] :=
  ∑ j ∈ Finset.range (d+1), C (f ((M^j) v) / j.factorial) * X ^ j

/-- Linear evaluation at a chosen time. -/
def orbitRow (M : Module.End K V) (f : Module.Dual K V) (d : ℕ) (t : K) :
    Module.Dual K V where
  toFun v := (orbitPoly M f d v).eval t
  map_add' v w := by
    simp only [orbitPoly, map_add, add_div, add_mul, Finset.sum_add_distrib, Polynomial.eval_add]
  map_smul' a v := by
    simp only [orbitPoly, map_smul, smul_eq_mul, mul_div_assoc, map_mul, mul_assoc,
      ← Finset.mul_sum, eval_mul, eval_C, RingHom.id_apply]

/-- The path starts at the given dual vector. -/
theorem orbitPoly_zero (M : Module.End K V) (f : Module.Dual K V) (d : ℕ) (v : V) :
    (orbitPoly M f d v).eval 0 = f v := by
  simp [orbitPoly, Finset.sum_range_succ', eval_finsetSum]

variable [CharZero K]

/-- The last possible term of the differentiated exponential is zero
because the given power of the operator annihilates every column. -/
theorem orbitPoly_deriv {M : Module.End K V} {d : ℕ} (h : M ^ (d+1) = 0)
    (f : Module.Dual K V) (v : V) :
    derivative (orbitPoly M f d v) = orbitPoly M f d (M v) := by
  unfold orbitPoly
  rw [Finset.sum_range_succ', map_add, map_sum, pow_zero X, mul_one, derivative_C, add_zero,
    Finset.sum_range_succ]
  have hz : (M^d) (M v) = 0 := by
    rw [← mul_apply_eq_comp, ← pow_succ, h]; rfl
  rw [hz, map_zero, zero_div, map_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : ((j+1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  rw [derivative_C_mul_X_pow, Nat.succ_sub_one, pow_succ M, mul_apply_eq_comp,
    Nat.factorial_succ, Nat.cast_mul, mul_comm ((j+1 : ℕ) : K)]
  congr 2
  rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hs]

/-- Nilpotent jumps preserve every relation on the old arithmetic orbit. -/
theorem move_nilpotent {S : Set (Module.Dual K V)} {M : Module.End K V} {d : ℕ}
    (hm : M ∈ stable S) (h : M ^ (d+1) = 0) {f : Module.Dual K V}
    (hf : f ∈ envelope S) (t : K) :
    orbitRow M f d t ∈ envelope S := by
  let P := orbitPoly M f d
  have hd (v : V) : derivative (P v) = P (M v) := orbitPoly_deriv h f v
  have hc (n : ℕ) (q : MvPolynomial V K) (hq : Vanishes S q) :
      (MvPolynomial.aeval P q).coeff n = 0 := by
    induction n generalizing q with
    | zero =>
      rw [coeff_zero_eq_eval_zero, specialize P 0 f (orbitPoly_zero M f d), hf q hq]
    | succ n ih =>
      have he := ih (D M q) (hm q hq)
      rw [← integrate_rule P hd, coeff_derivative] at he
      exact (mul_eq_zero.mp he).resolve_right (by exact_mod_cast Nat.succ_ne_zero n)
  intro p hp
  have he : MvPolynomial.aeval P p = 0 := by
    ext n
    rw [hc n p hp, coeff_zero]
  rw [← specialize P t (orbitRow M f d t) (fun _ => rfl), he, eval_zero]

end OddZeta.V3.TensorRow

#lint+ docBlameThm
