module

import Batteries.Tactic.Lint
public import OddZeta.PhaseRankSeparate
public import OddZeta.PhaseRankKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseRank · v0.3.1

A nonzero quadratic cofactor from five points in general position.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Finset Matrix

variable {n m : Fin 5 → ℤ}

/-- A nonzero component of a common relation supplies an independent
border row whenever the five evaluation rows are independent. -/
theorem Conic.border (hi : LinearIndependent ℤ (fun i => evalRow (n i) (m i)))
    {v : Fin 6 → ℤ} (he : ∀ i, evalRow (n i) (m i) ⬝ᵥ v = 0)
    {j : Fin 6} (hj : v j ≠ 0) :
    (sixRows n m (Pi.single j 1)).det ≠ 0 := by
  apply Matrix.nonsingular_iff_det_ne_zero.mp
  apply Matrix.Nonsingular.of_linearIndependent_row
  apply Fintype.linearIndependent_iff.mpr
  intro b hb i
  change ∑ t, b t • sixRows n m (Pi.single j 1) t = 0 at hb
  rw [Fin.sum_univ_succ,sixRows_zero] at hb
  simp only [sixRows_succ] at hb
  have hh := congrArg (fun z => z ⬝ᵥ v) hb
  simp only [add_dotProduct,smul_dotProduct,single_dotProduct,one_mul,sum_dotProduct,
    he,sum_const_zero,add_zero,zero_dotProduct,smul_eq_mul,mul_zero] at hh
  have h₀ : b 0 = 0 := (mul_eq_zero.mp hh).resolve_right hj
  rw [h₀,zero_smul,zero_add] at hb
  cases i using Fin.cases with
  | zero => exact h₀
  | succ k => exact Fintype.linearIndependent_iff.mp hi (fun t => b t.succ) hb k

/-- Five integral points with no collinear triple give a nonzero
determinant for one of the three quadratic unit rows. The argument is
entirely over the integers and requires no height hypothesis. -/
theorem conic_nonzero (h : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
    (n j-n i)*(m k-m i) ≠ (n k-n i)*(m j-m i)) :
    ∃ j : Fin 6, 3 ≤ j.val ∧ (sixRows n m (Pi.single j 1)).det ≠ 0 := by
  obtain ⟨v,hv,he⟩ := Conic.integral_kernel n m
  obtain ⟨j,hj,hj'⟩ := Conic.quadratic_index (h 0 1 2 (by decide) (by decide) (by decide)) hv he
  exact ⟨j,hj,Conic.border (Conic.row_independent h) he hj'⟩

end OddZeta.Search.Phase
end

#lint+ docBlameThm
