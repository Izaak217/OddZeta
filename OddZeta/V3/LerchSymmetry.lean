module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchValuations
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Ring

/-! # The symmetric logarithm correction in the exterior kernel · v3.0.0

For the endpoint arguments the second factor has a marked logarithm in the benchmark.
Symmetry then forces the whole quadratic correction into the benchmark. The external
comparison data in this file concern the pure weight-two extension periods.
-/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

/-- Symmetry of a tensor sum, tested against all pairs of algebraic-linear functionals. -/
def SymmetricSum {V I : Type} [AddCommGroup V] [Module AlgNumbers V] [Fintype I]
    (c : I → AlgNumbers) (A B : I → V) : Prop :=
  ∀ L R : V →ₗ[AlgNumbers] ℂ,
    (∑ i, c i • (L (A i) * R (B i) - L (B i) * R (A i))) = 0

/-- The comparison field has an algebraic-linear retraction, irrespective of its
transcendence degree or the size of the given family. -/
theorem comparison_projection :
    ∃ P : ℂ →ₗ[AlgNumbers] ℂ,
      (∀ z, P z ∈ comparisonField) ∧ ∀ z ∈ comparisonField, P z = z := by
  let U := (IntermediateField.adjoin AlgNumbers (Set.range Character.values)).toSubalgebra.toSubmodule
  obtain ⟨g, hg⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  rw [comparisonField_eq]
  refine ⟨U.subtype.comp g, fun z => (g z).property, ?_⟩
  intro z hz
  have he : g (U.subtype ⟨z, hz⟩) = ⟨z, hz⟩ := DFunLike.congr_fun hg (⟨z, hz⟩ : U)
  exact congrArg U.subtype he

/-- In a symmetric tensor with the second logarithm in the comparison field, the
sum of evaluated products is itself in the field. Individual products need not be. -/
theorem SymmetricSum.product_mem {V I : Type} [AddCommGroup V] [Module AlgNumbers V]
    [Fintype I] {c : I → AlgNumbers} {A B : I → V} (hs : SymmetricSum c A B)
    (L : V →ₗ[AlgNumbers] ℂ) (hB : ∀ i, L (B i) ∈ comparisonField) :
    (∑ i, c i • (L (A i) * L (B i))) ∈ comparisonField := by
  obtain ⟨P, hP, he⟩ := comparison_projection
  have h := hs L (P.comp L)
  simp only [LinearMap.comp_apply, he _ (hB _), smul_sub, Finset.sum_sub_distrib,
    sub_eq_zero] at h
  rw [h]
  exact sum_mem fun i _ => smul_mem_comparison _ (mul_mem (hB i) (hP _))

/-- The explicit span of degree-two extension periods, including the Tate square. -/
def degreeTwoPeriods : Submodule AlgNumbers ℂ :=
  Submodule.span AlgNumbers ({tau ^ 2} ∪
    Set.range (fun i : {j : Character.Index // j.j = 2} => i.val.value))

/-- Periods in this span already belong to the benchmark. -/
theorem degreeTwoPeriods_mem {z : ℂ} (hz : z ∈ degreeTwoPeriods) :
    z ∈ comparisonField := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    rcases hx with h | ⟨i, rfl⟩
    · rw [Set.mem_singleton_iff.mp h]
      exact pow_mem tau_mem_comparison 2
    · exact values_mem_comparison (some (.inr i.val))
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact smul_mem_comparison a hx

namespace Places

variable {V P W : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] (D : Places V P)

/-- Complementary factor with the sign dictated by the first polylogarithm. -/
def left (x : ℂ) : V := -D.v (1 - x)

/-- The branch change in the first logarithm is a benchmark constant. -/
theorem branch_mem {x : ℂ} (hx : EndpointArgument x) :
    li x 1 - D.log (D.left x) ∈ comparisonField := by
  obtain ⟨c, hc⟩ := D.lift hx
  rw [li_one hx.norm_lt, left, map_neg, hc, neg_add, add_sub_cancel_left]
  exact neg_mem (mul_mem (by norm_num) tau_mem_comparison)

/-- The logarithmic correction before it is reduced modulo the benchmark. -/
def correction (x : ℂ) : ℂ :=
  (li x 1 - D.log (D.left x)) * D.log (D.v x) +
    (2 : ℂ)⁻¹ * (D.log (D.left x) * D.log (D.v x))

/-- The two terms of the actual correction contribute nothing modulo the comparison
field when the tensor sum is symmetric. -/
theorem correction_mem {I : Type} [Fintype I] {x : I → ℂ} (hx : ∀ i, EndpointArgument (x i))
    {c : I → AlgNumbers} (hs : SymmetricSum c (D.left ∘ x) (D.v ∘ x)) :
    (∑ i, c i • D.correction (x i)) ∈ comparisonField := by
  simp only [correction, smul_add, Finset.sum_add_distrib]
  refine add_mem (sum_mem fun i _ => smul_mem_comparison _
    (mul_mem (D.branch_mem (hx i)) (D.log_argument_mem (hx i)))) ?_
  have hm := hs.product_mem D.log (fun i => D.log_argument_mem (hx i))
  have he (i) : c i • ((2 : ℂ)⁻¹ * (D.log (D.left (x i)) * D.log (D.v (x i)))) =
      (2 : ℂ)⁻¹ * (c i • (D.log (D.left (x i)) * D.log (D.v (x i)))) :=
    mul_left_comm (c i : ℂ) _ _
  simp only [he, ← Finset.mul_sum]
  exact mul_mem (inv_mem (by norm_num)) hm

/-- The exterior pairing detects all alternating tests on the algebraic classes
appearing in this calculation. The last field is the symmetric-square comparison for
the pure extension left after removing the actual logarithm correction. -/
structure Exterior (D : Places V P) (W : Type) [AddCommGroup W] [Module ℂ W] where
  /-- Exterior pairing, allowing an arbitrary faithful coordinate representation. -/
  pair : V →ₗ[ℂ] V →ₗ[ℂ] W
  /-- Diagonal products vanish. -/
  alternating : ∀ x, pair x x = 0
  /-- Evaluating alternating forms on the algebraic argument pairs. -/
  test : ∀ L R : V →ₗ[AlgNumbers] ℂ, ∃ f : W →ₗ[AlgNumbers] ℂ,
    ∀ x, EndpointArgument x →
      f (pair (D.left x) (D.v x)) =
        L (D.left x) * R (D.v x) - L (D.v x) * R (D.left x)
  /-- Pure extension comparison after the symmetric-square and branch subtraction. -/
  pure : ∀ {I : Type} [Fintype I] (x : I → ℂ) (_ : ∀ i, EndpointArgument (x i))
    (c : I → AlgNumbers), SymmetricSum c (D.left ∘ x) (D.v ∘ x) →
      (∑ i, c i • (li (x i) 2 - D.correction (x i))) ∈ degreeTwoPeriods

namespace Exterior

variable {D : Places V P} (E : Exterior D W)

/-- A vanishing exterior class forces symmetry of the tensor tested by any pair
of algebraic-linear scalar functionals. -/
theorem symmetric {I : Type} [Fintype I] {x : I → ℂ} (hx : ∀ i, EndpointArgument (x i))
    {c : I → AlgNumbers} (h : (∑ i, c i • -E.pair (D.v (1 - x i)) (D.v (x i))) = 0) :
    SymmetricSum c (D.left ∘ x) (D.v ∘ x) := by
  intro L R
  obtain ⟨f, hf⟩ := E.test L R
  have he (i) : -E.pair (D.v (1 - x i)) (D.v (x i)) = E.pair (D.left (x i)) (D.v (x i)) := by
    rw [left, map_neg, LinearMap.neg_apply]
  have ht := congrArg f h
  simp only [he, map_sum, map_smul, hf _ (hx _), map_zero] at ht
  exact ht

/-- At the endpoints the full exterior kernel has numerical value in the benchmark.
The symmetry calculation is essential for passing from the pure periods to the values. -/
theorem comparison (E : Exterior D W) :
    SymbolComparison 2 (fun x => -E.pair (D.v (1 - x)) (D.v x)) := by
  intro I _ x hx a ha
  have hs := E.symmetric hx ha
  have hp := degreeTwoPeriods_mem (E.pure x hx a hs)
  simp only [smul_sub, Finset.sum_sub_distrib] at hp
  simpa only [sub_add_cancel] using add_mem hp (D.correction_mem hx hs)

/-- The second normalized kernel input to the rank formula. -/
theorem kernel (E : Exterior D W) (J : Finset Index) :
    KernelLands (matrixTwo J D.v E.pair) (entries (lowPart J 2)) :=
  kernel_matrixTwo D.bracket E.pair E.alternating E.comparison J

end Exterior
end Places

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
