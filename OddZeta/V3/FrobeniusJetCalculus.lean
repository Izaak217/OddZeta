module

import Batteries.Tactic.Lint
public import OddZeta.V3.FrobeniusJetPacket

/-! # Polynomial reading on cyclic power trajectories · v3.0.0

Discard only the geometric factors in exponential polynomials.
The resulting algebraic operation respects addition and multiplication.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

namespace Frobenius

open Polynomial

variable {K : Type} [Field K]

/-- The polynomial obtained by replacing every geometric progression
of nonzero ratio by the constant one. -/
inductive Jet : (ℕ → K) → K[X] → Prop where
  /-- Keep the polynomial on one generalized eigenspace. -/
  | wave (a : Kˣ) (p : K[X]) : Jet (packet a p) p
  /-- Add readings over all occurring eigenvalues. -/
  | add {x y : ℕ → K} {p q : K[X]} : Jet x p → Jet y q → Jet (x+y) (p+q)

namespace Jet

variable {x y : ℕ → K} {p q : K[X]}

/-- Ordinary polynomial trajectories are unchanged. -/
theorem eval (p : K[X]) : Jet (fun n : ℕ => p.eval (n : K)) p := by
  have h : packet 1 p = fun n : ℕ => p.eval (n : K) := by
    funext n
    simp only [packet,Units.val_one,one_pow,one_mul]
  rw [← h]
  exact wave _ _

/-- A constant sequence gives the same constant polynomial. -/
theorem const (c : K) : Jet (fun _ => c) (C c) := by
  simpa only [eval_C] using eval (C c)

/-- The value at the zeroth power is unchanged. -/
theorem at_zero (h : Jet x p) : p.eval 0 = x 0 := by
  induction h with
  | wave a p => simp only [packet,pow_zero,Nat.cast_zero,one_mul]
  | add _ _ ih ik => rw [eval_add,ih,ik,Pi.add_apply]

/-- Multiplying two trajectories multiplies their polynomial readings,
including when different products of eigenvalues coincide. -/
theorem mul (h : Jet x p) (g : Jet y q) : Jet (x*y) (p*q) := by
  induction h with
  | wave a p =>
    induction g with
    | wave b q =>
      rw [← packet_mul]
      exact wave _ _
    | add _ _ ih ik =>
      rw [mul_add,mul_add]
      exact ih.add ik
  | add _ _ ih ik =>
    rw [add_mul,add_mul]
    exact ih.add ik

/-- Finite sums preserve a polynomial reading. -/
theorem sum {I : Type} (s : Finset I) {u : I → ℕ → K} {p : I → K[X]}
    (h : ∀ i ∈ s, Jet (u i) (p i)) : Jet (∑ i ∈ s, u i) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    simpa only [packet_zero] using wave 1 (0 : K[X])
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Jet

end Frobenius

end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
