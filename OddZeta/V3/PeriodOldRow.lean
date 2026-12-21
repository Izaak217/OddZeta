module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodFibre



/-! # One old comparison for an affine test · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Period


open Finset
open scoped Classical

variable {Γ K F A : Type} [Group Γ] [Field K] [Field F] [Algebra F ℂ]
variable [Fintype A] {R : RowTheory Γ K}

/-- A single cleared old row. This form does not require a solvable
image. It is used *before* taking powers of new periods. -/
structure OldRow (R : RowTheory Γ K) (c : A → F) where
  /-- Indices for one old presentation. -/
  B : Type
  /-- Finite rank. -/
  [finite : Fintype B]
  /-- Arithmetic translates. -/
  r : Γ → B → K
  /-- Numerical values. -/
  b : B → ℂ
  /-- Algebraic coordinates of the coefficients. -/
  d : B × A → AlgNumbers
  /-- One common denominator. -/
  scalar : ℂ
  /-- Clearing is reversible. -/
  nonzero : scalar ≠ 0
  /-- The actual coefficients after clearing. -/
  clear : ∀ i, (∑ j, algebraMap AlgNumbers ℂ (d (j,i)) * b j) =
    scalar * algebraMap F ℂ (c i)
  /-- The presentation in all three realizations. -/
  presented : R.presented B r b
  /-- The coefficient row spans after finite restriction. -/
  cyclic : ∀ H : Subgroup Γ, H.index ≠ 0 → Cyclic H r

attribute [instance] OldRow.finite

/-- Forget whether the old row action is solvable. -/
def Clearing.forget {c : A → F} (p : Clearing R c) : OldRow R c :=
  letI := p.finite
  ⟨p.B,p.r,p.b,p.d,p.scalar,p.nonzero,p.clear,p.presented,p.cyclic⟩

/-- A single line detects relations with the original, possibly
transcendental coefficients. The arithmetic condition concerns only
the joint action. -/
theorem OldRow.detect (test : R.FixedLine) (pair : PairClosed R)
    {c : A → F} (p : OldRow R c) {u : Γ → A → K} {v : A → ℂ}
    (h : R.presented A u v)
    (orbit : ∀ H : Subgroup Γ, H.index ≠ 0 →
      Cyclic H (fun g (j : p.B × A) => p.r g j.1 * u g j.2))
    (hc : (∑ i, c i • v i) = 0) : ∀ i, c i = 0 := by
  let := p.finite
  have hd : p.d = 0 := by
    apply test _ _ _ (pair p.B A p.r p.b u v p.presented h) orbit
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    calc
      _ = ∑ i, (∑ j, algebraMap AlgNumbers ℂ (p.d (j,i)) * p.b j) * v i := by
        simp only [Finset.sum_mul, mul_assoc]
      _ = p.scalar * ∑ i, c i • v i := by
        simp only [p.clear, Algebra.smul_def, Finset.mul_sum, mul_assoc]
      _ = 0 := by rw [hc, mul_zero]
  intro i
  have hm := (p.clear i).symm
  rw [hd] at hm
  simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero] at hm
  exact (map_eq_zero_iff _ (algebraMap F ℂ).injective).mp
    ((mul_eq_zero.mp hm).resolve_left p.nonzero)

/-- Specialization to symmetric powers of the joined relative paths. -/
theorem OldRow.affine [Infinite K] (test : R.FixedLine) (pair : PairClosed R)
    {N : ℕ} {c : Powers A N → F} (p : OldRow R c) {v : Γ → A → K} {y : A → ℂ}
    (h : R.presented (Powers A N) (moments N ∘ v) (moments N y))
    (lift : ∀ H : Subgroup Γ, H.index ≠ 0 → Fibre H p.r v N)
    (hc : (∑ i, c i • moments N y i) = 0) : ∀ i, c i = 0 :=
  p.detect test pair h (fun H hH => fibre_cyclic (p.cyclic H hH) (lift H hH)) hc

end OddZeta.V3.Period

#lint+ docBlameThm
