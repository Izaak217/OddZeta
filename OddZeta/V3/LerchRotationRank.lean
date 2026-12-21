module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchRotationFilter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Global class rank from one radical level at one prime · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset
open scoped Classical


namespace Rotation

variable {V P I : Type} [AddCommGroup V] [Module ℂ V]
    {J : Finset Index} {D : Places V P}

/-- The bracket action on a finite list of radicals. A rotation at q fixes the
abelian classes and all other prime radicals, and turns one complete fiber at q. -/
structure Action (J : Finset Index) (D : Places V P) where
  /-- Operators obtained by acting before scalar extension. -/
  T : Nat.Primes → V →ₗ[ℂ] V
  /-- Abelian classes are fixed. -/
  abelian : ∀ q, ∀ v ∈ D.space, T q v = v
  /-- The designated prime performs the prescribed rotation. -/
  own : ∀ i ∈ J, ¬i.Endpoint → ∀ b,
    T i.prime (D.v (1 - i.radical b)) = D.v (1 - i.radical (i.turn b))
  /-- All other rotations preserve the argument. -/
  other : ∀ i ∈ J, ¬i.Endpoint → ∀ q, i.prime ≠ q → ∀ b,
    T q (D.v (1 - i.radical b)) = D.v (1 - i.radical b)

/-- The remaining first-order arithmetic test (L) uses one prime and one
reduced period in the original bracket space, with no quotient or order factors. -/
def Local (J : Finset Index) (D : Places V P) : Prop :=
  ∀ {I : Type} [Fintype I] (x : I → Index), Function.Injective x →
    (∀ i, x i ∈ J) → (∀ i, ¬(x i).Endpoint) → ∀ k, (∀ i, (x i).k = k) →
    ∀ q, (∀ i, (x i).prime = q) → ∀ e, (∀ i, (x i).period = e) →
      LinearIndependent ℂ (fun i => (x i).baseClass D.v)

/-- Rotation eigenvalue at the specified prime. -/
def eigen (q : Nat.Primes) (i : Index) : ℂ := if i.prime = q then i.frequency else 1

/-- A nontrivial frequency across the prime actions determines the prime and period. -/
theorem same (i j : Index) (hi : ¬i.Endpoint)
    (he : eigen i.prime j = eigen i.prime i) :
    j.prime = i.prime ∧ j.period = i.period := by
  rw [eigen, eigen, ite_eq_left rfl] at he
  split at he
  · exact ⟨by assumption, j.frequency_order.symm.trans
      ((congrArg orderOf he).trans i.frequency_order)⟩
  · exact (i.frequency_ne hi he.symm).elim

namespace Action

variable (A : Action J D)

/-- The explicit rotation differences provide scalar tests on the nonabelian quotient. -/
def project : V →ₗ[ℂ] (Nat.Primes × Module.Dual ℂ V → ℂ) :=
  LinearMap.pi fun z => z.2.comp (A.T z.1 - LinearMap.id)

/-- The tests kill the abelian subspace. -/
theorem project_zero (v : V) (hv : v ∈ D.space) : A.project v = 0 := by
  funext z
  change z.2 (A.T z.1 v - v) = 0
  rw [A.abelian _ _ hv, sub_self, map_zero]

/-- A class satisfying all tests is invariant under each rotation. -/
theorem fixed {v : V} (hv : A.project v = 0) (q : Nat.Primes) : A.T q v = v := by
  apply sub_eq_zero.mp
  exact (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    (fun f => congrFun hv (q, f))

/-- The elementary action suffices to compute every eigenvalue of the full columns. -/
theorem class_eigen (q : Nat.Primes) (i : Index) (hJ : i ∈ J) (hi : ¬i.Endpoint) :
    A.T q (i.baseClass D.v) = eigen q i • i.baseClass D.v := by
  by_cases he : i.prime = q
  · subst q
    rw [eigen, ite_eq_left rfl]
    exact i.rotate_class D.v _ (A.own _ hJ hi)
  · rw [eigen, ite_eq_right he, one_smul, Index.baseClass]
    simp only [map_sum, map_smul, A.other _ hJ hi q he]

/-- The local rank in the full space gives global rank even after the abelian
classes are removed. The proof isolates the selected prime and frequency directly. -/
theorem rank (L : Local J D) [Fintype I] (x : I → Index)
    (hx : Function.Injective x) (hJ : ∀ i, x i ∈ J) (hn : ∀ i, ¬(x i).Endpoint)
    (k : ℕ) (hk : ∀ i, (x i).k = k) :
    LinearIndependent ℂ (fun i => A.project ((x i).baseClass D.v)) := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  let q := (x i).prime
  let a := fun j => eigen q (x j)
  have hv : A.project (∑ j, c j • (x j).baseClass D.v) = 0 := by
    rw [map_sum]
    simp only [map_smul]
    exact h
  have hi : a i ≠ 1 := by
    rw [show a i = (x i).frequency by unfold a q eigen; rw [ite_eq_left rfl]]
    exact (x i).frequency_ne (hn i)
  apply coefficient (fun j => (x j).baseClass D.v) (A.T q) a
    (fun j => A.class_eigen q _ (hJ j) (hn j)) c (A.fixed hv q) i hi
  have he (j : {j // a j = a i}) := same (x i) (x j.val) (hn i) j.property
  exact L (fun j : {j // a j = a i} => x j.val) (hx.comp Subtype.val_injective)
    (fun j => hJ j.val) (fun j => hn j.val) k (fun j => hk j.val) q
    (fun j => (he j).1) (x i).period (fun j => (he j).2)

/-- Combine the fixed-prime first-order test, the radical action and the local
endpoint data. This supplies all arithmetic ranks in the joint theorem. -/
def arithmetic (L : Local J D) (B : Boundary.Inputs J D) : ArithmeticRanks J D where
  U := Nat.Primes × Module.Dual ℂ V
  project := A.project
  abelian := A.project_zero
  rotation := A.rank L
  boundary x hx hJ he hs _ _ hk _ hp := B.rank x hx hJ he hs hk hp

end Action

end Rotation

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
