module

import Batteries.Tactic.Lint
public import OddZeta.PhaseRankRows
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseRankKernel · v0.3.1

The common integral kernel contains a genuinely quadratic coefficient.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Finset Matrix

namespace Conic

variable {n m : Fin 5 → ℤ}

/-- Six coefficient columns in five dimensions have an integer relation. -/
theorem integral_kernel (n m : Fin 5 → ℤ) :
    ∃ v : Fin 6 → ℤ, v ≠ 0 ∧ ∀ i, evalRow (n i) (m i) ⬝ᵥ v = 0 := by
  let c : Fin 6 → Fin 5 → ℤ := fun j i => evalRow (n i) (m i) j
  have h : ¬ LinearIndependent ℤ c := by
    intro hi
    have hle := hi.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_fin,Fintype.card_fin] at hle
    exact (by decide : ¬ 6 ≤ 5) hle
  obtain ⟨v,hv,j,hj⟩ := Fintype.not_linearIndependent_iff.mp h
  refine ⟨v,fun he => hj (congrFun he j),fun i => ?_⟩
  have he := congrFun hv i
  rw [Finset.sum_apply] at he
  rw [dotProduct_comm]
  simpa only [dotProduct,c,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using he

/-- An affine function vanishing at three noncollinear points is zero. -/
theorem affine_trivial {x y z : ℤ}
    (h : (n 1-n 0)*(m 2-m 0) ≠ (n 2-n 0)*(m 1-m 0))
    (he : ∀ i, x + n i*y + m i*z = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  let Δ := (n 1-n 0)*(m 2-m 0) - (n 2-n 0)*(m 1-m 0)
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr h
  have h₁ (i) : (n i-n 0)*y + (m i-m 0)*z = 0 := by
    linarith only [he i,he 0]
  have hy : Δ*y = 0 := by
    calc
      _ = (m 2-m 0)*((n 1-n 0)*y + (m 1-m 0)*z) -
          (m 1-m 0)*((n 2-n 0)*y + (m 2-m 0)*z) := by unfold Δ;ring
      _ = _ := by rw [h₁,h₁,mul_zero,mul_zero,sub_zero]
  have hz : Δ*z = 0 := by
    calc
      _ = (n 1-n 0)*((n 2-n 0)*y + (m 2-m 0)*z) -
          (n 2-n 0)*((n 1-n 0)*y + (m 1-m 0)*z) := by unfold Δ;ring
      _ = _ := by rw [h₁,h₁,mul_zero,mul_zero,sub_zero]
  have hey := (mul_eq_zero.mp hy).resolve_left hΔ
  have hez := (mul_eq_zero.mp hz).resolve_left hΔ
  exact ⟨by simpa [hey,hez] using he 0,hey,hez⟩

/-- Any nonzero relation must use one of the final three columns. -/
theorem quadratic_index
    (h : (n 1-n 0)*(m 2-m 0) ≠ (n 2-n 0)*(m 1-m 0))
    {v : Fin 6 → ℤ} (hv : v ≠ 0) (he : ∀ i, evalRow (n i) (m i) ⬝ᵥ v = 0) :
    ∃ j : Fin 6, 3 ≤ j.val ∧ v j ≠ 0 := by
  by_contra hn
  have hz (j : Fin 6) (hj : 3 ≤ j.val) : v j = 0 :=
    Classical.byContradiction fun ht => hn ⟨j,hj,ht⟩
  have h₃ := hz 3 (by decide)
  have h₄ := hz 4 (by decide)
  have h₅ := hz 5 (by decide)
  have ht (i) : v 0 + n i*v 1 + m i*v 2 = 0 := by
    simpa [dotProduct,Fin.sum_univ_six,evalRow,h₃,h₄,h₅] using he i
  obtain ⟨h₀,h₁,h₂⟩ := affine_trivial h ht
  apply hv
  funext i
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅

end Conic

end OddZeta.Search.Phase
end

#lint+ docBlameThm
