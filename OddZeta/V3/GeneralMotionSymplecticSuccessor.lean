module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticDetection

/-! # A common coefficient row for the following genus · v3.0.0

The finite list of numerators can share a denominator. Its old
coefficients are first put on a single old row. Tensoring this row
with both new comparisons provides the next coefficient row.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open scoped Classical
open GeneralMotion (Regular PolynomialMap)
open Period (Powers moments)

variable {D V₀ C U F : Type} [Fintype D] [AddCommGroup V₀] [Module ℚ V₀]
    [Fintype U] [Field F] [Algebra F ℂ] {degree : D → ℕ}
    {R : Words ℚ V₀ degree} {S₀ : Set (End ℚ V₀)} {N : ℕ} {x : U → ℂ}

open Period (Cyclic OldRow PairClosed)

variable {Γ K B Y G : Type} [Group Γ] [Field K] [Fintype Y] [Fintype B]
    [Field G] [Algebra G ℂ] {T : RowTheory Γ K}

/-- Join one cyclic comparison to an old row representing the coefficients
of a whole finite list of expressions with one common denominator. -/
def joinOld (pair : PairClosed T) {u : Γ → Y → K} {z : Y → ℂ}
    {c : B × Y → F} (old : OldRow T c) (row : T.presented Y u z)
    (cyclic : ∀ H : Subgroup Γ, H.index ≠ 0 →
      Cyclic H (fun g (j : old.B × Y) => old.r g j.1 * u g j.2))
    (target : B → G) (δ : ℂ) (hn : δ ≠ 0)
    (read : ∀ b, (∑ j, c (b,j) • z j) = δ * algebraMap G ℂ (target b)) :
    OldRow T target where
  B := old.B × Y
  r g j := old.r g j.1 * u g j.2
  b j := old.b j.1 * z j.2
  d i := old.d (i.1.1,i.2,i.1.2)
  scalar := old.scalar * δ
  nonzero := mul_ne_zero old.nonzero hn
  clear b := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    calc
      _ = ∑ j, (∑ i, algebraMap AlgNumbers ℂ (old.d (i,b,j)) * old.b i) * z j := by
        simp only [Finset.sum_mul,mul_assoc]
      _ = old.scalar * ∑ j, c (b,j) • z j := by
        simp only [old.clear,Algebra.smul_def,Finset.mul_sum,mul_assoc]
      _ = _ := by rw [read,mul_assoc]
  presented := pair old.B Y _ _ _ _ old.presented row
  cyclic := cyclic

/-- Common list of expanded old coefficients for the compact and relative row. -/
def Cell.batch (X : Cell R S₀ F N x) (E : Frame R S₀ C) (c : B → Powers U N × Y → F)
    (i : B × C × Y) : F := X.expandPair E (c i.1) i.2

/-- The same two new comparisons construct a full cyclic row for a finite list
of rational expressions, usable as old coefficients at the next stage. -/
def Cell.successor [CharZero F] [Fintype C] (X : Cell R S₀ F N x) (E : Frame R S₀ C)
    (pair : PairClosed T) {u : Γ → C → K} {v : Γ → Y → K} {y : Y → ℂ}
    (c : B → Powers U N × Y → F) (old : OldRow T (X.batch E c))
    (pure : T.presented C u (E.reduced X.W X.base)) (relative : T.presented Y v y)
    (joint : ∀ H : Subgroup Γ, H.index ≠ 0 →
      Cyclic H (fun g (j : old.B × C × Y) => old.r g j.1 * (u g j.2.1 * v g j.2.2)))
    (target : B → G) (δ : ℂ) (hn : δ ≠ 0)
    (read : ∀ b, (∑ j, c b j • (moments N x j.1 * y j.2)) = δ * algebraMap G ℂ (target b)) :
    OldRow T target :=
  joinOld pair old (pair C Y _ _ _ _ pure relative) joint target δ hn
    (fun b => (X.expandPair_sum E (c b) y).trans (read b))
end OddZeta.V3.Symplectic

#lint+ docBlameThm
