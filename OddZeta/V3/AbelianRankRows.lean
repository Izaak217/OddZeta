module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchIndependence
public import OddZeta.V3.BetaMotionRank
public import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

import Mathlib.Tactic.Abel

/-! # Rank of affine relative periods · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.AbelianRank

open Submodule
open scoped Classical

variable {K B E I J : Type} [Field K] [Field B] [Field E]
    [Algebra K B] [Algebra B E] [Fintype J]

/-- Linear part of the integration row, with coefficients extended
from the algebraic field to the field of complete periods. -/
def pair (B : Type) [Field B] [Algebra K B] [Algebra B E] (z : J → E) (p : J → K) : E :=
  ∑ j, algebraMap K B (p j) • z j

/-- An affine system of integrals in compact path coordinates. -/
def read (c : I → B) (M : I → J → K) (z : J → E) (i : I) : E :=
  algebraMap B E (c i) + pair B z (M i)

/-- A linear dependence of classes gives an affine relation.
The boundary constants are allowed to be different at every row. -/
theorem combine {L : Type} [Fintype L] {M : I → J → K} (c : I → B)
    (z : J → E) (e : L → I) (i : I) (a : L → K)
    (h : ∑ k, a k • M (e k) = M i) :
    read c M z i = algebraMap B E (c i - ∑ k, algebraMap K B (a k) * c (e k)) +
      ∑ k, algebraMap K B (a k) • read c M z (e k) := by
  unfold read pair
  rw [← h]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Algebra.smul_def, map_sum, map_mul, map_sub, mul_add,
    Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
  rw [Finset.sum_comm]
  abel

/-- Scalar extension does not lower the rank of the chosen independent
de Rham restrictions. -/
theorem independent {M : I → J → K} {z : J → E}
    (hz : AlgebraicIndependent B z) (c : I → B) (hi : LinearIndependent K M) :
    AlgebraicIndependent B (read c M z) :=
  Lerch.algebraicIndependent_affine_rows hz
    (linearIndependent_algebraMap_comp_iff.mpr hi) c

end OddZeta.V3.AbelianRank

#lint+ docBlameThm
