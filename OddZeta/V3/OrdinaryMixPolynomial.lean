module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixBasic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixPolynomial · v3.0.0

Finite coefficient test for linear independence after clearing denominators.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Finset

namespace Test

open MvPolynomial

variable {J σ κ : Type} [Fintype J] {K : Type} [Field K] [CharZero K]

/-- The union of the actual monomial supports across the entire finite list. -/
def monomials (P : J → MvPolynomial σ K) : Finset (σ →₀ ℕ) := by
  classical
  exact univ.biUnion fun j => (P j).support

/-- Rational coefficient array, with one row per retained monomial and
number-field basis component. -/
def array (b : Module.Basis κ ℚ K) (P : J → MvPolynomial σ K) :
    Matrix (↥(monomials P) × κ) J ℚ :=
  Matrix.of fun t j => b.coord t.2 ((P j).coeff t.1.val)

/-- The compressed coefficient matrix has exactly the same rational
linear relations as the full polynomial list. -/
theorem relations (b : Module.Basis κ ℚ K) (P : J → MvPolynomial σ K) (a : J → ℚ) :
    (∑ j, a j • P j) = 0 ↔ (∑ j, a j • (array b P).col j) = 0 := by
  classical
  have he (m : ↥(monomials P)) (i : κ) :
      b.coord i ((∑ j, a j • P j).coeff m.val) =
        (∑ j, a j • (array b P).col j) (m,i) := by
    simp only [coeff_sum,coeff_smul,map_sum,map_smul,Finset.sum_apply,
      Pi.smul_apply,Matrix.col_apply,array,Matrix.of_apply]
  constructor
  · intro h
    funext ⟨m,i⟩
    rw [← he,h]
    simp
  · intro h
    apply MvPolynomial.ext
    intro m
    by_cases hm : m ∈ monomials P
    · apply b.repr.injective
      ext i
      rw [← Module.Basis.coord_apply,he ⟨m,hm⟩ i,h]
      simp
    · have hn (j : J) : m ∉ (P j).support :=
        fun h' => hm (mem_biUnion.mpr ⟨j,mem_univ _,h'⟩)
      simp only [coeff_sum,coeff_smul]
      simp [fun j => notMem_support_iff.mp (hn j)]

/-- Full column rank is tested over the rationals after expanding every
algebraic coefficient in the same basis. -/
theorem polynomial_iff (b : Module.Basis κ ℚ K) (P : J → MvPolynomial σ K) :
    LinearIndependent ℚ P ↔ (array b P).rank = Fintype.card J := by
  have he : LinearIndependent ℚ P ↔ LinearIndependent ℚ (array b P).col := by
    simp_rw [Fintype.linearIndependent_iff,relations b P]
  rw [he,linearIndependent_iff_card_eq_finrank_span,
    Matrix.rank_eq_finrank_span_cols,Set.finrank,eq_comm]

end Test

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
