module

import Batteries.Tactic.Lint
public import OddZeta.PhaseMoments
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Tactic.FinCases
public import Mathlib.LinearAlgebra.Matrix.Notation
/-! # OddZeta.PhaseDeterminant · v0.3.1

Elementary real determinant bounds and the unipotent change of columns in Appendix A.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Finset Matrix
open scoped Topology


/-- Scale each row and column independently in the permutation expansion. -/
theorem det_bound {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ)
    (u v : ι → ℝ) (h : ∀ i j, |M i j| ≤ u i * v j) :
    |M.det| ≤ (Fintype.card (Equiv.Perm ι):ℝ) * ((∏ i, u i)*(∏ j, v j)) := by
  rw [det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hd (σ : Equiv.Perm ι) :
      |((Equiv.Perm.sign σ:ℤ):ℝ) * ∏ j, M (σ j) j| ≤ (∏ i, u i)*(∏ j, v j) := by
    have hs : |((Equiv.Perm.sign σ:ℤ):ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he <;> rw [he] <;> norm_num
    rw [abs_mul,hs,one_mul,Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => h (σ i) i)).trans_eq ?_
    rw [prod_mul_distrib,Equiv.prod_comp]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := Finset.univ) (fun σ _ => hd σ)

/-- Send a point on the Veronese surface to the six columns controlled by
the restored phase. Here q is the ratio of the two reciprocal coefficients. -/
def shear (k b c q : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1,0,-b,0,q*b-c,b^2;
     0,1,-k,0,q*k-b,2*k*b;
     0,0,1,0,-q,-2*b;
     0,0,0,1,-k,k^2;
     0,0,0,0,1,-2*k;
     0,0,0,0,0,1]

/-- This column change preserves all six by six determinants. -/
theorem shear_det (k b c q : ℝ) : (shear k b c q).det = 1 := by
  have h : (shear k b c q).IsUpperTriangular := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact (by exact absurd h (by decide))
  rw [det_of_isUpperTriangular h]
  exact prod_eq_one (fun i _ => by fin_cases i <;> rfl)

/-- Ordinary evaluation row over the reals. -/
def feature (x y : ℝ) : Fin 6 → ℝ := ![1,x,y,x^2,x*y,y^2]

/-- Evaluation in the new coordinates. -/
def centeredRow (x l c q : ℝ) : Fin 6 → ℝ := ![1,x,l,x^2,x*l-c-q*l,l^2]

set_option maxHeartbeats 600000 in
/-- Exact polynomial identities for the shear. -/
theorem restore_feature (x y k b c q : ℝ) :
    feature x y ᵥ* shear k b c q = centeredRow x (y-k*x-b) c q := by
  funext j
  fin_cases j <;>
    simp [vecMul,dotProduct,feature,shear,centeredRow,Fin.sum_univ_succ] <;> ring

end OddZeta.Search.Phase
end

#lint+ docBlameThm
