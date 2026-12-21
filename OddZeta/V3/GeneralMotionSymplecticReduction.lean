module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticFrame

/-! # The rational quotient after a change of coefficient field · v3.0.0

The same rational matrices project to the quotient and lift its
chosen basis after extension of scalars. These maps are given in
coordinates on the original and reduced columns.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open scoped Classical

variable {D V₀ C : Type} [Fintype D] [AddCommGroup V₀] [Module ℚ V₀]
    {degree : D → ℕ} {R : Words ℚ V₀ degree} {S₀ : Set (End ℚ V₀)}
    (E : Frame R S₀ C) (K : Type) [Field K] [CharZero K]

/-- Extension of a rational column into a characteristic zero field. -/
def rationalColumn {I : Type} : (I → ℚ) →ₗ[ℚ] (I → K) where
  toFun z i := z i
  map_add' z y := by funext i; simp only [Pi.add_apply,Rat.cast_add]
  map_smul' a z := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Rat.cast_mul,Rat.smul_def]

/-- Evaluation of a scalar-extended column. -/
theorem rationalColumn_apply {I : Type} (z : I → ℚ) (i : I) :
    rationalColumn K z i = (z i : K) := rfl

namespace Frame

/-- Matrix of rational projection to the word quotient in the chosen basis. -/
def projectK : (D → K) →ₗ[K] (C → K) :=
  ∑ d, (LinearMap.proj d : (D → K) →ₗ[K] K).smulRight (rationalColumn K (E.project d))

/-- A projected column is the indicated sum of rational coordinates. -/
theorem projectK_apply (z : D → K) :
    E.projectK K z = ∑ d, z d • rationalColumn K (E.project d) := by
  simp only [projectK,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]

/-- The projection agrees with the coordinates of the rational quotient map. -/
theorem projectK_cast (z : D → ℚ) (i : C) :
    E.projectK K (rationalColumn K z) i =
      ((E.basis.repr ((R.relations S₀).mkQ z) i : ℚ) : K) := by
  let L := (E.basis.coord i).comp (R.relations S₀).mkQ
  have he : L z = ∑ d, z d * E.project d i := by
    conv_lhs => rw [← Finset.univ_sum_single z,map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hd : Pi.single d (z d) = z d • (Pi.single d 1 : D → ℚ) := by
      rw [← Pi.single_smul,smul_eq_mul,mul_one]
    rw [hd,map_smul,smul_eq_mul]
    rfl
  change _ = (L z : K)
  simp only [E.projectK_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    rationalColumn_apply,he,Rat.cast_sum,Rat.cast_mul]

variable [Fintype C]

/-- Scalar extension of the chosen column lifts. -/
def liftK : (C → K) →ₗ[K] (D → K) :=
  ∑ i, (LinearMap.proj i : (C → K) →ₗ[K] K).smulRight (rationalColumn K (E.lift i))

/-- Explicit lifted column. -/
theorem liftK_apply (z : C → K) :
    E.liftK K z = ∑ i, z i • rationalColumn K (E.lift i) := by
  simp only [liftK,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]

/-- Lifting and projecting returns every extended column unchanged. -/
theorem project_lift (z : C → K) : E.projectK K (E.liftK K z) = z := by
  rw [E.liftK_apply,map_sum]
  funext i
  simp [Finset.sum_apply,E.projectK_cast,E.chosen,Finsupp.single_apply,apply_ite]

/-- The rational lifts are independent over every field of comparison. -/
theorem liftK_injective : Function.Injective (E.liftK K) :=
  Function.LeftInverse.injective (E.project_lift K)

/-- The rational projection is still onto. -/
theorem projectK_surjective : Function.Surjective (E.projectK K) :=
  Function.RightInverse.surjective (E.project_lift K)

end Frame
end OddZeta.V3.Symplectic

#lint+ docBlameThm
