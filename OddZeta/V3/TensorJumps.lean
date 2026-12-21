module

import Batteries.Tactic.Lint
public import OddZeta.V3.TensorFlow
import Mathlib.Tactic.Ring

/-! # Conjugation by one common diagonal element · v3.0.0

All higher positive jumps disappear upon extraction of the linear term.
There is no group logarithm and no need to integrate a general Lie algebra.
-/

@[expose] public section

namespace OddZeta.V3.TensorRow

open Polynomial Finset

variable {K V J : Type} [Field K] [AddCommGroup V] [Module K V]
  {S : Set (Module.Dual K V)} {M A : Module.End K V} {t : K}

/-- Passage to the nth power in an eigenoperator identity. -/
theorem jump_pow (h : M*A = t • (A*M)) (n : ℕ) :
    M*A^n = t^n • (A^n*M) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm,
      smul_smul, ← mul_assoc, ← pow_succ, ← pow_succ]

/-- Transport a row along any positive power. -/
theorem comp_pow (h : ∀ f ∈ S, f.comp A ∈ S) {f : Module.Dual K V} (hf : f ∈ S)
    (n : ℕ) : f.comp (A^n) ∈ S := by
  induction n with
  | zero => rw [pow_zero]; exact hf
  | succ n ih => rw [pow_succ]; exact h _ ih

/-- Undo a positive power on a stable arithmetic orbit. -/
theorem pre_pow (h : ∀ f ∈ S, ∃ g ∈ S, g.comp A = f) {f : Module.Dual K V} (hf : f ∈ S)
    (n : ℕ) : ∃ g ∈ S, g.comp (A^n) = f := by
  induction n with
  | zero => rw [pow_zero]; exact ⟨f, hf, rfl⟩
  | succ n ih =>
    obtain ⟨y, hy, h'⟩ := ih
    obtain ⟨g, hg, rfl⟩ := h y hy
    rw [pow_succ']
    exact ⟨g, hg, h'⟩

/-- Extract the entire first jump of a unipotent element acting on the
right of the rows, allowing arbitrary higher jumps. -/
theorem first_jump [Fintype J] (ht : Function.Injective fun n : ℕ => t ^ n)
    (ha : ∀ f ∈ S, f.comp A ∈ S) (hi : ∀ f ∈ S, ∃ g ∈ S, g.comp A = f)
    (R : J → Module.End K V) (w : J → ℕ)
    (hm : M*A = t • (A*M)) (hr : ∀ j, R j * A = t ^ (2 + w j) • (A * R j))
    (hu : ∀ f ∈ S, f.comp (1 + M + ∑ j, R j) ∈ S) :
    M ∈ stable S := by
  apply extract (Set.infinite_range_of_injective ht)
  intro f hf
  let P : V → K[X] := fun v => C (f v) + X * C (f (M v)) +
    X^2 * ∑ j, X^(w j) * C (f (R j v))
  refine ⟨P, fun v => by simp [P], fun v => ?_, ?_⟩
  · simp [P, derivative_mul]
  rintro _ ⟨n, rfl⟩
  obtain ⟨g, hg, he⟩ := pre_pow hi hf n
  have h (v : V) : g ((A^n) v) = f v := congrFun (congrArg DFunLike.coe he) v
  refine ⟨_, comp_pow ha (hu g hg) n, fun v => ?_⟩
  have step (B : Module.End K V) (c : K) (hb : B * A = c • (A * B)) :
      g (B ((A^n) v)) = c ^ n * f (B v) := by
    rw [← mul_apply_eq_comp, jump_pow hb, LinearMap.smul_apply, map_smul, smul_eq_mul,
      mul_apply_eq_comp, h]
  simp only [P, Polynomial.eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_finsetSum,
    LinearMap.comp_apply, LinearMap.add_apply, one_apply_eq_self, LinearMap.sum_apply,
    map_add, map_sum, step M t hm, h]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [step _ _ (hr j), ← mul_assoc, ← pow_add, ← pow_mul, ← pow_mul, Nat.mul_comm]

end OddZeta.V3.TensorRow

#lint+ docBlameThm
