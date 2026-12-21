module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchSpan
public import Mathlib.Data.Fintype.BigOperators

/-! # Changing independently chosen rows in every block · v3.0.0

A block can have its own column set, its own row set and its own profile matrix.
The base field is arbitrary.
-/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset

variable {K A B : Type*} [Field K] [CommRing A] [Algebra K A]
  {I J : B → Type*}

/-- Extend the chosen profile in one block by zero on all other blocks. -/
def blockRow [DecidableEq B] (C : ∀ b, I b → J b → K)
    (i : Σ b, I b) (j : Σ b, J b) : K :=
  (Pi.single (M := fun b => J b → K) i.1 (C i.1 i.2)) j.1 j.2

variable [Fintype B] [DecidableEq B] [∀ b, Fintype (I b)] [∀ b, Fintype (J b)]

omit [∀ b, Fintype (J b)] in
/-- A weighted sum of block rows, at a column of one block, depends only on rows in that block. -/
theorem blockRow_combination (C : ∀ b, I b → J b → K) (v : (Σ b, I b) → K)
    (b : B) (j : J b) :
    Fintype.linearCombination K (blockRow C) v ⟨b, j⟩ =
      Fintype.linearCombination K (C b) (fun i => v ⟨b, i⟩) j := by
  simp only [Fintype.linearCombination_apply, Fintype.sum_sigma, Finset.sum_apply,
    Pi.smul_apply, blockRow]
  rw [sum_eq_single b]
  · simp only [Pi.single_eq_same]
  · intro d _ hd
    simp only [Pi.single_eq_of_ne (Ne.symm hd), Pi.zero_apply, smul_zero, sum_const_zero]
  · simp

omit [∀ b, Fintype (J b)] in
/-- The whole rectangular matrix has independent rows exactly when every individual
profile matrix does. Empty selections are allowed in each block. -/
theorem linearIndependent_blockRow_iff (C : ∀ b, I b → J b → K) :
    LinearIndependent K (blockRow C) ↔ ∀ b, LinearIndependent K (C b) := by
  simp only [linearIndependent_iff_injective_fintypeLinearCombination]
  constructor
  · intro h b v w hv
    let lift : (I b → K) → ((Σ d, I d) → K) :=
      fun f t => Pi.single (M := fun d => I d → K) b f t.1 t.2
    have he : lift v = lift w := by
      apply h
      funext ⟨d, j⟩
      rw [blockRow_combination, blockRow_combination]
      by_cases hd : d = b
      · subst d
        simpa only [lift, Pi.single_eq_same] using congrFun hv j
      · simp only [lift, Pi.single_eq_of_ne hd]
    funext i
    simpa only [lift, Pi.single_eq_same] using congrFun he ⟨b, i⟩
  · intro h v w hv
    funext ⟨b, i⟩
    have he : (fun i => v ⟨b, i⟩) = (fun i => w ⟨b, i⟩) := by
      apply h b
      funext j
      rw [← blockRow_combination, ← blockRow_combination, hv]
    exact congrFun he i

omit [∀ b, Fintype (I b)] in
/-- Applying a block row to the full list computes its own local linear form. -/
theorem blockRow_apply (C : ∀ b, I b → J b → K) (x : (Σ b, J b) → A) (i : Σ b, I b) :
    ∑ j, blockRow C i j • x j = ∑ j, C i.1 i.2 j • x ⟨i.1, j⟩ := by
  obtain ⟨b, i⟩ := i
  rw [Fintype.sum_sigma, sum_eq_single b]
  · simp only [blockRow, Pi.single_eq_same]
  · intro d _ hd
    simp only [blockRow, Pi.single_eq_of_ne hd, Pi.zero_apply, zero_smul, sum_const_zero]
  · simp

omit [DecidableEq B] in
/-- Under joint independence of the input coordinates, independent choices of profiles can
be made separately at each block and the conclusion remains joint. -/
theorem algebraicIndependent_blocks_iff (C : ∀ b, I b → J b → K)
    {x : (Σ b, J b) → A} (hx : AlgebraicIndependent K x) :
    AlgebraicIndependent K (fun i : Σ b, I b => ∑ j, C i.1 i.2 j • x ⟨i.1, j⟩) ↔
      ∀ b, LinearIndependent K (C b) := by
  classical
  have he := algebraicIndependent_rows_iff (M := blockRow C) hx
  simp only [blockRow_apply, linearIndependent_blockRow_iff] at he
  exact he

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
