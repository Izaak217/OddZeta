module

import Batteries.Tactic.Lint
public import OddZeta.V3.AbelianRankRows
public import Mathlib.LinearAlgebra.Quotient.Basic



/-! # Relative period coordinates modulo constants · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.AbelianRank

open Submodule MvPolynomial
open scoped Classical

variable {K B E I J : Type} [Field K] [Field B] [Field E]
    [Algebra K B] [Algebra B E] [Fintype J]

/-- Passage from an integral to its class modulo the specified base field. -/
def reduce (B E : Type) [Field B] [Field E] [Algebra B E] :
    E →ₗ[B] E ⧸ LinearMap.range (Algebra.linearMap B E) :=
  (LinearMap.range (Algebra.linearMap B E)).mkQ

/-- A boundary constant contributes zero. -/
theorem reduce_scalar (E : Type) [Field E] [Algebra B E] (a : B) :
    reduce B E (algebraMap B E a) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr ⟨a,rfl⟩

/-- Independent values stay linearly independent after constants are discarded. -/
theorem independent_modulo {z : J → E} (hz : AlgebraicIndependent B z) :
    LinearIndependent B (reduce B E ∘ z) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  simp only [Function.comp_apply, ← map_smul, ← map_sum] at hc
  obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.range
    (Algebra.linearMap B E))).mp hc
  change algebraMap B E a = ∑ j, c j • z j at ha
  have eq : C a = ∑ j, c j • (X j : MvPolynomial J B) := by
    apply hz
    simpa only [aeval_C, map_sum, map_smul, aeval_X] using ha
  have ha0 : a = 0 := by
    have h := congrArg (aeval (R := B) (fun _ : J => (0:B))) eq
    simpa using h
  apply Fintype.linearIndependent_iff.mp hz.linearIndependent c
  rw [← ha,ha0,map_zero]

/-- Cosets of affine input rows factor through the restriction matrix. -/
theorem reduce_read (c : I → B) (M : I → J → K) (z : J → E) :
    reduce B E ∘ read c M z = (Fintype.linearCombination B (reduce B E ∘ z)) ∘
      (fun i => algebraMap K B ∘ M i) := by
  funext i
  change reduce B E (algebraMap B E (c i) + ∑ j, algebraMap K B (M i j) • z j) =
    ∑ j, algebraMap K B (M i j) • reduce B E (z j)
  simp only [map_add,reduce_scalar,zero_add,map_sum,map_smul]
end OddZeta.V3.AbelianRank

#lint+ docBlameThm
