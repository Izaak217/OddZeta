module

import Batteries.Tactic.Lint
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Tactic.Ring

/-! # The first homogeneous part on all finite tensor columns · v3.0.0

Each column v labels a formal variable. A product of such variables is
the value on a pure tensor. The variables are formally independent. We
use additivity in v only after evaluating at an actual linear row.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.TensorRow

open MvPolynomial

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- Leibniz action on a product of columns. -/
def D (M : Module.End K V) : Derivation K (MvPolynomial V K) (MvPolynomial V K) :=
  mkDerivation K fun v => X (M v)

/-- The action on a single column. -/
@[simp] theorem D_X (M : Module.End K V) (v : V) : D M (X v) = X (M v) :=
  mkDerivation_X _ _ _

/-- Product rule in ring notation. -/
theorem D_mul (M : Module.End K V) (p q : MvPolynomial V K) :
    D M (p * q) = p * D M q + q * D M p := (D M).leibniz p q

variable (f : Module.Dual K V) (M N : Module.End K V)

/-- Additivity of the direction after evaluation. -/
theorem eval_add (p : MvPolynomial V K) :
    aeval f (D (M+N) p) = aeval f (D M p) + aeval f (D N p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p v hp =>
    simp only [D_mul, map_add, map_mul, D_X, aeval_X, LinearMap.add_apply, hp]
    ring

/-- Scalar extension of the direction after evaluation. -/
theorem eval_smul (a : K) (p : MvPolynomial V K) :
    aeval f (D (a • M) p) = a * aeval f (D M p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  | mul_X p v hp =>
    simp only [D_mul, map_add, map_mul, D_X, aeval_X, LinearMap.smul_apply, map_smul,
      smul_eq_mul, hp]
    ring

/-- Mixed slots cancel in the commutator. The order here is the order
of the operators on columns, with rows acting on the right. -/
theorem eval_comm (p : MvPolynomial V K) :
    aeval f (D (M*N-N*M) p) = aeval f (D M (D N p)) - aeval f (D N (D M p)) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p v hp =>
    simp only [D_mul, map_add, map_mul, D_X, aeval_X, LinearMap.sub_apply, map_sub,
      mul_apply_eq_comp, hp]
    ring

/-- A polynomial vanishes on the specified family of rows. -/
def Vanishes (S : Set (Module.Dual K V)) (p : MvPolynomial V K) : Prop :=
  ∀ f ∈ S, aeval f p = 0

/-- Rows satisfying every finite column relation of the original family. -/
def envelope (S : Set (Module.Dual K V)) : Set (Module.Dual K V) :=
  {f | ∀ p, Vanishes S p → aeval f p = 0}

/-- Each original row lies in the envelope. -/
theorem subset_envelope (S : Set (Module.Dual K V)) : S ⊆ envelope S :=
  fun _ hf _ hp => hp _ hf

/-- Endomorphisms for which all finite tensor relations are stable. -/
def stable (S : Set (Module.Dual K V)) : Submodule K (Module.End K V) where
  carrier := {M | ∀ p, Vanishes S p → Vanishes S (D M p)}
  zero_mem' := by
    intro p _ f _
    simpa only [zero_smul, zero_mul] using eval_smul f (0 : Module.End K V) 0 p
  add_mem' := by
    intro A B ha hb p hp f hf
    rw [eval_add, ha p hp f hf, hb p hp f hf, add_zero]
  smul_mem' := by
    intro a A ha p hp f hf
    rw [eval_smul, ha p hp f hf, mul_zero]

/-- Closure under brackets is valid for the same family of rows. -/
theorem bracket {S : Set (Module.Dual K V)} {A B : Module.End K V}
    (ha : A ∈ stable S) (hb : B ∈ stable S) : A*B-B*A ∈ stable S := by
  intro p hp f hf
  rw [eval_comm, ha _ (hb p hp) f hf, hb _ (ha p hp) f hf, sub_zero]

end OddZeta.V3.TensorRow

#lint+ docBlameThm
