module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionOver
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Field

/-! # Parity homogenization of compact matrix words · v3.0.0

A fixed quadratic expression for the multiplier raises every word
to one common degree per parity. All words in a finite test are
treated simultaneously, with no restriction on the genera.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open GeneralMotion (Regular)

variable {K V D : Type} [Field K] [AddCommGroup V] [Module K V]
    {degree : D → ℕ}

/-- A finite family of homogeneous matrix polynomials with the
quadratic multiplier in the same realization. -/
structure Words (K V : Type) [Field K] [AddCommGroup V] [Module K V]
    {D : Type} (degree : D → ℕ) where
  /-- The raw matrix words. -/
  word : D → End K V → K
  /-- The chosen quadratic expression for the multiplier. -/
  mu : End K V → K
  /-- Polynomial dependence on the matrix entries. -/
  regular : ∀ d, Regular (word d)
  /-- Homogeneity before adjustment. -/
  scale : ∀ d (a : K) m, word d (a • m) = a ^ degree d * word d m
  /-- Regularity of the multiplier. -/
  mu_regular : Regular mu
  /-- The chosen expression has degree two. -/
  mu_scale : ∀ (a : K) m, mu (a • m) = a^2 * mu m

variable [Fintype D]

/-- A common bound for both parity groups. -/
def bound (degree : D → ℕ) := Finset.univ.sup degree

/-- Number of multiplier factors needed to raise the degree. -/
def pad (degree : D → ℕ) (d : D) := bound degree - degree d / 2

/-- Homogeneous degree reached in the even or odd block. -/
def blockDegree (degree : D → ℕ) (i : ℕ) := 2 * bound degree + i

/-- The padded degree depends only on parity. -/
theorem degree_eq (degree : D → ℕ) (d : D) :
    2 * pad degree d + degree d = blockDegree degree (degree d % 2) := by
  have he : degree d ≤ bound degree := Finset.le_sup (f := degree) (Finset.mem_univ d)
  unfold pad blockDegree
  omega

namespace Words

variable (W : Words K V degree)

/-- Compact entries homogenized separately in each parity. -/
def padded (d : D) (m : End K V) := W.mu m ^ pad degree d * W.word d m

/-- The homogeneous words remain polynomial. -/
theorem padded_regular (d : D) : Regular (W.padded d) :=
  (W.mu_regular.pow _).mul (W.regular d)

/-- A scalar on the compact matrix acts by the block degree. -/
theorem padded_scale (d : D) (a : K) (m : End K V) :
    W.padded d (a • m) = a ^ blockDegree degree (degree d % 2) * W.padded d m := by
  rw [padded,padded,W.mu_scale,W.scale,mul_pow,← pow_mul,← degree_eq,pow_add]
  exact mul_mul_mul_comm _ _ _ _

/-- The sign at the negative matrix is the original parity. -/
theorem padded_neg (d : D) (m : End K V) :
    W.padded d (-m) = (-1 : K) ^ (degree d % 2) * W.padded d m := by
  have he := W.padded_scale d (-1) m
  rw [neg_one_smul,blockDegree,pow_add,Even.neg_one_pow (even_two_mul _),one_mul] at he
  exact he

end Words
end OddZeta.V3.Symplectic

#lint+ docBlameThm
