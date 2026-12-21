module

import Batteries.Tactic.Lint
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Order.Ring.Nat

/-! # The power projector on the residue quotient · v3.0.0

The operator acts on the labelled torus pair, before the Tate twist.
Only its action on the successive subquotients is used. There is
no power endomorphism of the ambient open cube in this argument.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube

open Finset

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {d : ℕ}

/-- The numerator of the spectral projector, evaluated from the top
factor downwards. -/
def numerator (P : Module.End K V) (e : ℕ → K) : ℕ → Module.End K V
  | 0 => LinearMap.id
  | q + 1 => (numerator P e q).comp (P - e q • LinearMap.id)

/-- One factor of the annihilating polynomial. -/
theorem numerator_succ (P : Module.End K V) (e : ℕ → K) (q : ℕ) (v : V) :
    numerator P e (q+1) v = numerator P e q (P v - e q • v) := rfl

/-- The product commutes with any intertwiner of the operators. -/
theorem numerator_natural (P : Module.End K V) (Q : Module.End K W)
    (f : V →ₗ[K] W) (he : ∀ v, f (P v) = Q (f v)) (e : ℕ → K) (q : ℕ) (v : V) :
    f (numerator P e q v) = numerator Q e q (f v) := by
  induction q generalizing v with
  | zero => rfl
  | succ q ih => rw [numerator_succ, numerator_succ, ih, map_sub, map_smul, he]

/-- Diagonal value on an eigenvector. -/
theorem numerator_eigen (P : Module.End K V) (e : ℕ → K) {v : V} {α : K}
    (hv : P v = α • v) (q : ℕ) :
    numerator P e q v = (∏ i ∈ range q, (α - e i)) • v := by
  induction q with
  | zero => simp [numerator]
  | succ q ih =>
    rw [numerator_succ, hv, ← sub_smul, map_smul, ih, smul_smul, prod_range_succ, mul_comm]

/-- A length d+1 filtration carrying the scalar power action on its
successive quotients. The last quotient is marked by a functional. -/
structure Filtered (K V : Type) [Field K] [AddCommGroup V] [Module K V] (d : ℕ) where
  /-- Pullback by the torus power map. -/
  P : Module.End K V
  /-- Scalar on each graded quotient, prior to any twist. -/
  val : ℕ → K
  /-- Distinct powers up through degree d. -/
  distinct : ∀ i < d, val d ≠ val i
  /-- Step q contains the first q factors. -/
  step : ℕ → Submodule K V
  /-- The bottom step vanishes. -/
  start : step 0 = ⊥
  /-- The final step is the whole quotient. -/
  finish : step (d + 1) = ⊤
  /-- Graded scalar action. -/
  lower : ∀ q ≤ d, ∀ v ∈ step (q + 1), P v - val q • v ∈ step q
  /-- Ordered top torus quotient. -/
  top : V →ₗ[K] K
  /-- All lower factors die in the top quotient. -/
  ker : top.ker = step d
  /-- The top quotient is one-dimensional and nonzero. -/
  onto : ∃ v, top v = 1

/-- The integral power map with exponent m+1 has the required
separation of eigenvalues over any characteristic-zero field. -/
theorem separate [CharZero K] {m : ℕ} (hm : 0 < m) (i : ℕ) (hi : i < d) :
    ((m + 1 : ℕ) : K) ^ d ≠ ((m + 1 : ℕ) : K) ^ i := by
  have h : (m + 1) ^ d ≠ (m + 1) ^ i :=
    (pow_right_strictMono₀ (show 1 < m + 1 by omega) hi).ne'
  exact_mod_cast h

namespace Filtered

variable (A : Filtered K V d)

/-- The truncated product annihilates the relevant step. -/
theorem kills (q : ℕ) (hq : q ≤ d+1) (v : V) (hv : v ∈ A.step q) :
    numerator A.P A.val q v = 0 := by
  induction q generalizing v with
  | zero =>
    rw [A.start, Submodule.mem_bot] at hv
    exact hv
  | succ q ih =>
    rw [numerator_succ]
    exact ih (by omega) _ (A.lower q (by omega) v hv)

/-- The complete annihilating polynomial on the quotient. -/
theorem annihilates (v : V) : numerator A.P A.val (d+1) v = 0 :=
  A.kills _ le_rfl _ (by rw [A.finish]; exact Submodule.mem_top)

/-- The last quotient sees the specified eigenvalue. -/
theorem top_action (v : V) : A.top (A.P v) = A.val d * A.top v := by
  have h := A.lower d le_rfl v (by rw [A.finish]; exact Submodule.mem_top)
  rw [← A.ker, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h
  exact h

/-- The normalizing product. -/
def denominator : K := ∏ q ∈ range d, (A.val d - A.val q)

/-- It is invertible, including for d = 0. -/
theorem denominator_ne : A.denominator ≠ 0 :=
  prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (A.distinct i (mem_range.mp hi))

/-- The spectral projection to degree d on the residue quotient. -/
def projector : Module.End K V := A.denominator⁻¹ • numerator A.P A.val d

/-- The image is unchanged by normalized projection to the last quotient. -/
theorem top_projector (v : V) : A.top (A.projector v) = A.top v := by
  have h : ∀ n : ℕ, A.top (numerator A.P A.val n v) =
      (∏ i ∈ range n, (A.val d - A.val i)) * A.top v := by
    intro n
    induction n generalizing v with
    | zero => simp [numerator]
    | succ n ih =>
      rw [numerator_succ, ih, map_sub, map_smul, smul_eq_mul, A.top_action, prod_range_succ]
      ring
  rw [projector, LinearMap.smul_apply, map_smul, smul_eq_mul, h]
  exact inv_mul_cancel_left₀ A.denominator_ne _

/-- The image lies in the required eigenspace. -/
theorem eigen (v : V) : A.P (A.projector v) = A.val d • A.projector v := by
  have h := A.annihilates v
  rw [numerator_succ, map_sub, map_smul, sub_eq_zero] at h
  rw [projector, LinearMap.smul_apply, map_smul,
    numerator_natural A.P A.P A.P (fun _ => rfl), h, smul_comm]

/-- Conversely the projector is the identity on that eigenspace. -/
theorem fixed {v : V} (hv : A.P v = A.val d • v) : A.projector v = v := by
  rw [projector, LinearMap.smul_apply, numerator_eigen _ _ hv, smul_smul]
  change (A.denominator⁻¹ * A.denominator) • v = v
  rw [inv_mul_cancel₀ A.denominator_ne, one_smul]

/-- Idempotence of the normalized projector. -/
theorem idempotent (v : V) : A.projector (A.projector v) = A.projector v :=
  A.fixed (A.eigen v)

/-- Every lower factor is annihilated. -/
theorem zero_of_top {v : V} (hv : A.top v = 0) : A.projector v = 0 := by
  have h : v ∈ A.step d := by rw [← A.ker, LinearMap.mem_ker]; exact hv
  rw [projector, LinearMap.smul_apply, A.kills d (by omega) _ h, smul_zero]

/-- Exactly one lift in the projected subspace has each top coordinate. -/
theorem unique {u v : V} (hu : A.projector u = u) (hv : A.projector v = v)
    (he : A.top u = A.top v) : u = v := by
  have h := A.zero_of_top (v := u-v) (by rw [map_sub, he, sub_self])
  rwa [map_sub, hu, hv, sub_eq_zero] at h

/-- A canonical lift of the marked top generator. -/
def generator : V := A.projector (Classical.choose A.onto)

/-- The lifted generator has the correct top marking. -/
theorem generator_top : A.top A.generator = 1 := by
  rw [generator, A.top_projector]
  exact Classical.choose_spec A.onto

/-- The image of the projector is the line generated by this lift. -/
theorem image (v : V) : A.projector v = A.top v • A.generator := by
  apply A.unique (A.idempotent v)
  · rw [map_smul, generator, A.idempotent]
  · rw [A.top_projector, map_smul, A.generator_top, smul_eq_mul, mul_one]

/-- A commuting action on the quotient acts on that generator by the
scalar on its top Tate quotient. -/
theorem generator_action (Q : Module.End K V) (α : K) (hc : ∀ v, Q (A.P v) = A.P (Q v))
    (ht : ∀ v, A.top (Q v) = α * A.top v) :
    Q A.generator = α • A.generator := by
  have he (v : V) : Q (A.projector v) = A.projector (Q v) := by
    rw [projector, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
      numerator_natural A.P A.P Q hc]
  rw [show Q A.generator = A.projector (Q A.generator) by rw [← he, generator, A.idempotent],
    A.image, ht, A.generator_top, mul_one]

end Filtered

end OddZeta.V3.Character.Cube

#lint+ docBlameThm

