module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependence
public import Mathlib.RingTheory.Flat.Localization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreTransport · v3.0.0

Rational rank in the actual group is unchanged on extension of
scalars from the real numbers to the complex numbers.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms.Abel

open Real Set MeasureTheory Filter Topology

variable {m s t a b x y u v : ℝ}


open TensorProduct WeierstrassCurve

/-- Rational rank of an indexed list in a commutative group, with
arbitrary torsion allowed in the ambient group. -/
def groupRank {A J : Type*} [AddCommGroup A] (v : J → A) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range (fun j => (1:ℚ) ⊗ₜ[ℤ] v j)))

/-- Injective maps preserve the full rational rank. -/
theorem rank_map {A B J : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Injective f) (v : J → A) :
    groupRank (f ∘ v) = groupRank v := by
  let g := f.toIntLinearMap.baseChange ℚ
  have := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  have hg : Function.Injective g :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ) f.toIntLinearMap hf
  let w := fun j => (1:ℚ) ⊗ₜ[ℤ] v j
  have he : g '' Set.range w = Set.range (fun j => (1:ℚ) ⊗ₜ[ℤ] (f ∘ v) j) := by
    rw [← Set.range_comp]
    congr 1
  unfold groupRank
  rw [← he,← Submodule.map_span]
  exact (Submodule.equivMapOfInjective g hg _).finrank_eq.symm

/-- Extension of real points to the complex curve. -/
def complexMap (m : ℝ) : RealPoints m →+ ((realCurve m).baseChange ℂ).toAffine.Point :=
  Affine.Point.map (W' := (realCurve m).toAffine) (Algebra.ofId ℝ ℂ)

/-- The rank in the ordinary rank formula is the rank of the same
marked displacement list over the complex numbers. -/
theorem complex_rank {J : Type*} (hm : m ∈ Ioo (0:ℝ) 1) (t : J → ℝ) :
    groupRank (fun j => complexMap m (marked hm (t j))) = pointRank hm t :=
  rank_map (complexMap m) (Affine.Point.map_injective _) (marked hm ∘ t)


end OddZeta.V3.Legendre.Forms.Abel

#lint+ docBlameThm
