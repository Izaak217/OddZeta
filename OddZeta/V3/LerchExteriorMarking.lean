module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchExteriorDescent
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The rational two-column extension comparison after symmetric-square subtraction · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Alternating

open Finset
open scoped Classical

open Primitive Symbols
open scoped TensorProduct


variable {I V P : Type} [AddCommGroup V] [Module ℂ V]
    {D : Places V P} {x : I → ℂ}

/-- A marked extension presentation on an arbitrary finite list of endpoints.
The space includes the rational Betti shear, so periods are linear before passing
to the quotient by the Tate-square line. The only exactness requirement is that
the pure kernel is covered by the old marked two-column family and this line. -/
structure Marking (D : Places V P) (x : I → ℂ) where
  /-- The rational space of marked extensions of the second Tate line by
  the combined first Kummer extension. -/
  E : Type
  /-- Addition of extensions. -/
  [add : AddCommGroup E]
  /-- Rational multiples. -/
  [rat : Module ℚ E]
  /-- Projection modulo the bottom unit. -/
  image : E →ₗ[ℚ] (V ⊗[ℚ] V)
  /-- The upper-corner period in the chosen marking. -/
  period : E →ₗ[ℚ] ℂ
  /-- Pushout of the ordinary polylogarithm object at each argument. -/
  cube : I → E
  /-- Pullback of the symmetric square on the corresponding two classes. -/
  symmetric : I → E
  /-- The pushed-out Kummer tensor. -/
  cube_image : ∀ i, image (cube i) = D.left (x i) ⊗ₜ[ℚ] D.v (x i)
  /-- The product sends the unordered pair to the sum of its two orders. -/
  symmetric_image : ∀ i, image (symmetric i) =
    D.left (x i) ⊗ₜ[ℚ] D.v (x i) + D.v (x i) ⊗ₜ[ℚ] D.left (x i)
  /-- Changing the first logarithm by a Tate multiple changes the upper corner. -/
  cube_period : ∀ i, period (cube i) + (li (x i) 1 - D.log (D.left (x i))) *
    D.log (D.v (x i)) = li (x i) 2
  /-- The symmetric-square entry is the product of the two marked logarithms. -/
  symmetric_period : ∀ i, period (symmetric i) = D.log (D.left (x i)) * D.log (D.v (x i))
  /-- A change of Betti lift. -/
  shear : E
  /-- Its normalized period. -/
  shear_period : period shear = tau ^ 2
  /-- Labels for a covering family of pure classes in the common abelian field. -/
  H : Type
  /-- Marked two-column extensions. -/
  old : H → E
  /-- Exactness at the lifted extension space, with the shear retained. -/
  cover : LinearMap.ker image ≤ Submodule.span ℚ ({shear} ∪ Set.range old)
  /-- Fourier coefficients of each pure period in weight two. -/
  coeff : H → ({i : Character.Index // i.j = 2} →₀ AlgNumbers)
  /-- Rational change of the chosen marked pure lift. -/
  offset : H → ℚ
  /-- The conductor comparison on each of the covering generators. -/
  old_period : ∀ h, period (old h) = offset h • tau ^ 2 +
    (coeff h).sum (fun i a ↦ a • i.val.value)

attribute [instance] Marking.add Marking.rat

namespace Marking

variable (M : Marking D x)

/-- Signed Baer difference with half the symmetric-square pullback. -/
def difference (i : I) : M.E := M.cube i - (2 : ℚ)⁻¹ • M.symmetric i

/-- Half the alternating tensor remains after projection modulo the unit. -/
theorem image_difference (i : I) :
    M.image (M.difference i) = (2 : ℚ)⁻¹ • wedge (D.left (x i)) (D.v (x i)) := by
  rw [difference,map_sub,_root_.map_smul,M.cube_image,M.symmetric_image,wedge]
  module

/-- The actual second-order correction, including the chosen branches, is
the upper corner of the Baer difference. -/
theorem period_difference (i : I) :
    M.period (M.difference i) = li (x i) 2 - D.correction (x i) := by
  rw [difference,map_sub,_root_.map_smul,M.symmetric_period,Rat.smul_def,← M.cube_period,
    Places.correction]
  push_cast
  ring

/-- The period of any pure class reduces to the weight-two benchmark, by
exactness and the specified comparison on the covering family. -/
theorem pure (e : M.E) (he : M.image e = 0) : M.period e ∈ degreeTwoPeriods := by
  have hs := M.cover (LinearMap.mem_ker.mpr he)
  clear he
  induction hs using Submodule.span_induction with
  | mem e he =>
    rcases he with h|⟨h,rfl⟩
    · rw [Set.mem_singleton_iff.mp h,M.shear_period]
      exact Submodule.subset_span (Or.inl rfl)
    · rw [M.old_period]
      refine Submodule.add_mem _ ?_ ?_
      · exact (degreeTwoPeriods.restrictScalars ℚ).smul_mem _ (Submodule.subset_span (Or.inl rfl))
      · exact degreeTwoPeriods.sum_mem fun i _ ↦ degreeTwoPeriods.smul_mem _
          (Submodule.subset_span (Or.inr ⟨i,rfl⟩))
  | zero => rw [map_zero]; exact degreeTwoPeriods.zero_mem
  | add a b _ _ ha hb => rw [map_add]; exact degreeTwoPeriods.add_mem ha hb
  | smul a e _ h =>
    rw [_root_.map_smul]
    exact (degreeTwoPeriods.restrictScalars ℚ).smul_mem a h

include M in
/-- A rational alternating relation makes the Baer difference pure. -/
theorem rational_kernel [Fintype I] (r : I → ℚ)
    (hr : (∑ i, r i • wedge (D.left (x i)) (D.v (x i))) = 0) :
    (∑ i, r i • (li (x i) 2 - D.correction (x i))) ∈ degreeTwoPeriods := by
  have he : M.image (∑ i, r i • M.difference i) = 0 := by
    rw [map_sum]
    simp only [_root_.map_smul,M.image_difference]
    simp_rw [smul_comm _ ((2 : ℚ)⁻¹)]
    rw [← Finset.smul_sum,hr,smul_zero]
  have h := M.pure _ he
  rw [map_sum] at h
  simpa only [_root_.map_smul,M.period_difference] using h

end Marking

end OddZeta.V3.Lerch.Alternating
end

#lint+ docBlameThm
