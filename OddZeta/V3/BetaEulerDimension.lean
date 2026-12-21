module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerSpans
public import OddZeta.V3.BetaEulerMonomials
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerDimension · v3.0.0

Exact linear dimension of the whole table modulo the coefficient
field over all levels simultaneously.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion

open Beta Beta.Euler Finset

variable {n : ℕ} {D : Type} [LinearOrder D]
variable {R W : Type*} [Field R] [CharZero R] [AddCommGroup W] [Module R W]

variable {ι : Type} {q : ι → ℕ} {J : ι → Type} [∀ i, LinearOrder (J i)]
    {t : ∀ i, J i → ℝ} {B : IntermediateField ℚ ℂ}

variable [Fintype ι] [∀ i, Fintype (J i)]

/-- Independence modulo constants by adjoining a single constant slot. -/
theorem coset_independent (h : AlgebraicIndependent B (readValues q t)) :
    LinearIndependent B (coset B ∘ linearValues q t) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc u
  simp only [Function.comp_apply,← map_smul,← map_sum] at hc
  obtain ⟨a,ha⟩ := coset_zero.mp hc
  let d : Option (LinearList q J) → B := fun o => o.elim (-a) c
  have hd : ∑ v, d v • augmented q t v = 0 := by
    rw [Fintype.sum_option]
    change (-a) • (1:ℂ) + ∑ v, c v • linearValues q t v = 0
    rw [← ha,Algebra.smul_def,map_neg,mul_one,neg_add_cancel]
  exact Fintype.linearIndependent_iff.mp (augmented_independent h) d hd (some u)

/-- Linear dimension of the entire ordered table modulo constants. -/
theorem linear_dimension (H : Ground B q t) (h : AlgebraicIndependent B (readValues q t)) :
    Module.finrank B (Submodule.span B (Set.range (coset B ∘ readAll q t))) =
      ∑ i, 2*((q i-1)/2)*Fintype.card (J i)*(Fintype.card (J i)+1) := by
  rw [coset_span H,finrank_span_eq_card (coset_independent h),card_linear H.level]


end OddZeta.V3.LevelMotion

#lint+ docBlameThm
