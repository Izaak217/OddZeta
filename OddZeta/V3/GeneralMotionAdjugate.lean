module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionPolynomial
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Regularity of determinants and adjugates · v3.0.0

The inverse of a unit in any finite-dimensional algebra can be
cleared using the left multiplication matrix. The regularity of
the resulting entries is proved by the determinant expansion.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion


variable {K A I X : Type} [Field K] [Ring A] [Algebra K A]
    [Fintype I] [DecidableEq I] [AddCommGroup X] [Module K X]

namespace PolynomialMap

/-- A matrix-valued map is regular if all entries are regular. -/
theorem of_entries {M : X → Matrix I I K} (h : ∀ i j, Regular (fun x => M x i j)) :
    PolynomialMap K M := by
  intro f
  have he (x : X) : f (M x) = ∑ i, ∑ j, M x i j * f (Matrix.single i j 1) := by
    have he := congrArg f (Matrix.matrix_eq_sum_single (M x))
    rw [map_sum] at he
    refine he.trans (Finset.sum_congr rfl (fun i _ => ?_))
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← smul_eq_mul,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]
  simp only [he]
  refine Regular.sum Finset.univ (fun i (x : X) =>
    ∑ j, M x i j * f (Matrix.single i j 1)) ?_
  intro i _
  exact Regular.sum Finset.univ (fun j x => M x i j * f (Matrix.single i j 1))
    (fun j _ => (h i j).mul (.const _))

/-- The determinant of a regular matrix is regular. -/
theorem det {M : X → Matrix I I K} (h : PolynomialMap K M) :
    Regular (fun x => (M x).det) := by
  simp only [Matrix.det_apply']
  refine Regular.sum Finset.univ (fun σ (x : X) =>
    ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, M x (σ i) i) ?_
  intro σ _
  apply Regular.mul (.const _)
  exact Regular.prod Finset.univ (fun i x => M x (σ i) i)
    (fun i _ => h (Matrix.entryLinearMap K K (σ i) i))

/-- The full adjugate matrix is a polynomial map without invertibility assumptions. -/
theorem adjugate {M : X → Matrix I I K} (h : PolynomialMap K M) :
    PolynomialMap K (fun x => (M x).adjugate) := by
  apply of_entries
  intro i j
  simp only [Matrix.adjugate_apply]
  apply det
  apply of_entries
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact .const _
  · simp only [Matrix.updateRow_ne ha]
    exact h (Matrix.entryLinearMap K K a b)

end PolynomialMap
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
