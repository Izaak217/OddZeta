module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixSamples
public import OddZeta.V3.OrdinaryMixMonomials
public import OddZeta.V3.OrdinaryMixDepthBinary
public import OddZeta.V3.OrdinaryMixLegendreField
public import OddZeta.V3.DepthIndependence
public import OddZeta.V3.PeriodLegendre
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixFour · v3.0.0

The four entries of the selection example, with their precise
finite comparison tests and no independent coefficient assumption.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Examples

open Binary Legendre

/-- Polylogarithm and the binary grid. -/
def core : Fin 2 → Coordinate := ![.inr liThree,two]

/-- The traversal word, with inner weight two and outer weight three. -/
def double : ℝ := Depth.integral [Letter.F,Letter.Z,Letter.F,Letter.Z,Letter.Z] (1/3)

/-- The traversal word evaluates to the required analytic coefficient. -/
theorem double_eq : (double:ℂ) = Depth.B (1/3) 3 2 := Depth.at_three.1

/-- Prepend the double sum to the polylogarithm and binary grid. -/
def middle : Option (Fin 2) → Coordinate := extend (.inr double) core

/-- The final list in order K, B, Li and the binary grid. -/
def four : Option (Option (Fin 2)) → Coordinate :=
  extend (.inr (Forms.K (1/3))) middle

/-- Period membership for all three actual real numbers is unconditional. -/
theorem four_mem : Periods four := by
  rintro (_|(_|i)) x he
  · have h : Forms.K (1/3) = x := Sum.inr.inj he
    rw [← h]
    exact SquareChart.third_example
  · have h : double = x := Sum.inr.inj he
    rw [← h,double_eq]
    exact Depth.at_three.2
  fin_cases i
  · have h : liThree = x := Sum.inr.inj he
    rw [← h,li_value]
    exact curvePeriodField.mul_mem
      (curvePeriodField.div_mem curvePeriodField.one_mem (by norm_num))
      (PeriodField.index_mem liSlot.val.val)
  · cases he

/-- The two first-order generators come from distinct slots in the
retained joint ordinary table. -/
theorem core_initial (H : Lerch.OrdinaryConclusion) : InitialLI core := by
  refine monomial_initial H.joint ![.inl liSlot,.inr logTwo] ?_
    ![1/3,128/225] ?_ ![1,4] ?_ ?_
  · intro i j
    fin_cases i <;> fin_cases j <;> simp
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;> norm_num
  intro i
  fin_cases i <;> norm_num [core,alpha_ordinary,li_value,logTwo_value,alpha_two]

/-- The exact preceding field for testing the double sum. -/
def firstField : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ (Set.range (fun i => (alpha (core i):ℂ)))

/-- The exact preceding field for the compact elliptic comparison,
including the algebraic scalars and the Tate period. -/
def nextField : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ ((AlgNumbers : Set ℂ) ∪ {2*(Real.pi:ℂ)*Complex.I} ∪
    Set.range (fun i => (alpha (middle i):ℂ)))

/-- The parameter 1/3 requires a single compact comparison and no marked paths. -/
def elliptic : Samples (fun _ : Unit => Fin 0) where
  m _ := 1/3
  t _ j := Fin.elim0 j
  hm _ := by constructor <;> norm_num
  ht _ j := Fin.elim0 j
  algm _ := by
    rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    exact AlgNumbers.div_mem AlgNumbers.one_mem (by norm_num)
  algt _ j := Fin.elim0 j

/-- Tests on that single compact comparison. -/
def EllipticTests : Prop :=
  ∀ N (d : Period.Slice Unit (Period.Affine (fun _ : Unit => Fin 0)) N → nextField),
    Nonempty (Period.GeometricTest elliptic.M (Period.pathValues elliptic) N d)

/-- Convert a relative transcendence statement into nonmembership. -/
theorem outside {L : IntermediateField ℚ ℂ} {x : ℂ} (h : Transcendental L x) :
    x ∉ L := fun hx => h (isAlgebraic_algebraMap (A := ℂ) (⟨_,hx⟩ : L))

variable {G K : Type} [Group G] [Field K]

/-- The binary row test inserts the F Z F Z Z coordinate. -/
theorem middle_initial (H : Lerch.OrdinaryConclusion)
    (R : MvPolynomial (Fin 1) firstField → RowTheory G K)
    (test : ∀ p, (R p).FixedLine)
    (data : ∀ p, Nonempty (Binary.Test (R p) (fun _ => (double:ℂ)) p)) :
    InitialLI middle := by
  apply (core_initial H).extend_field (L := firstField)
  · exact fun i => IntermediateField.subset_adjoin ℚ _ ⟨i,rfl⟩
  exact outside ((Binary.independent R test data).transcendental 0)

/-- Full initial rational independence from the ordinary comparison,
the binary word tests and just one compact elliptic comparison. -/
theorem four_initial (H : Lerch.OrdinaryConclusion)
    (R : MvPolynomial (Fin 1) firstField → RowTheory G K)
    (test : ∀ p, (R p).FixedLine)
    (data : ∀ p, Nonempty (Binary.Test (R p) (fun _ => (double:ℂ)) p))
    (E : EllipticTests) : InitialLI four := by
  apply (middle_initial H R test data).extend_field (L := nextField)
  · exact fun i => IntermediateField.subset_adjoin ℚ _ (.inr ⟨i,rfl⟩)
  have ha : AlgNumbers ≤ nextField :=
    fun _ hx => IntermediateField.subset_adjoin ℚ _ (.inl (.inl hx))
  have ht : 2*(Real.pi:ℂ)*Complex.I ∈ nextField :=
    IntermediateField.subset_adjoin ℚ _ (.inl (.inr rfl))
  exact outside ((Period.joint_legendre elliptic ha ht E).transcendental (.inl ()))

end Examples

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
