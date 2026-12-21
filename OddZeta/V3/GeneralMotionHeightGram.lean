module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionHeightLimits
public import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.Ring

/-! # Gram matrices from individual height estimates · v3.0.0

Polarize the canonical height only on the basis and on pair sums.
The individual degree estimates provide a rational limiting matrix,
before checking nonsingularity by arbitrary integral combinations.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

namespace Height

open Filter
open scoped Topology

variable {I T U : Type} [Fintype I] [deI : DecidableEq I] [AddCommGroup U] [muU : Module ℚ U]

/-- The integral combination of the marked point family. -/
def combine (p : I → U) (z : I → ℤ) := ∑ i, z i • p i

/-- Arithmetic data for the images of a varying point under a fixed
integral basis of the geometric endomorphisms. -/
structure Estimate (I T U : Type) [Fintype I] [AddCommGroup U] [Module ℚ U] where
  /-- Height of the argument on the base line. -/
  h : T → ℝ
  /-- Classes of the endomorphism images modulo torsion. -/
  p : T → I → U
  /-- The polarized canonical height. -/
  B : U →ₗ[ℚ] U →ₗ[ℚ] ℝ
  /-- Symmetry of the polarized height. -/
  symmetric : ∀ u v, B u v = B v u
  /-- The rational coefficient of the base height for a single endomorphism. -/
  d : (I → ℤ) → ℚ
  /-- Positivity of the degree of each nonconstant pullback. -/
  positive : ∀ z, z ≠ 0 → 0 < d z
  /-- The error bound is allowed to depend on the integral combination. -/
  bound : ∀ z, ∃ C, ∀ t, |B (combine (p t) z) (combine (p t) z) - h t * d z| ≤ C

namespace Estimate

variable (E : Estimate I T U) {u : ℕ → T}

/-- The limiting Gram matrix is rational by polarization on the basis. -/
def limit : Matrix I I ℚ := Matrix.of fun i j =>
  (E.d (Pi.single i 1 + Pi.single j 1) - E.d (Pi.single i 1) - E.d (Pi.single j 1))/2

/-- The actual Gram matrix divided by the base height. -/
def gram (t : T) : Matrix I I ℝ := Matrix.of fun i j => E.B (E.p t i) (E.p t j) / E.h t

omit deI in
/-- For each fixed integral combination its normalized height tends to the slope. -/
theorem combination_limit (hh : Tendsto (fun n => E.h (u n)) atTop atTop) (z : I → ℤ) :
    Tendsto (fun n => E.B (combine (E.p (u n)) z) (combine (E.p (u n)) z) / E.h (u n))
      atTop (𝓝 (E.d z : ℝ)) := by
  obtain ⟨_,he⟩ := E.bound z
  exact normalized hh (fun n => he (u n))

omit deI muU in
/-- Additivity in the integral combination. -/
theorem combine_add (p : I → U) (z w : I → ℤ) :
    combine p (z+w) = combine p z + combine p w := by
  simp only [combine,Pi.add_apply,add_smul,Finset.sum_add_distrib]

omit muU in
/-- A basis coefficient extracts the corresponding point. -/
theorem combine_single (p : I → U) (i : I) : combine p (Pi.single i 1) = p i := by
  rw [combine,Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

/-- Entrywise convergence of the Gram matrices, at every sequence
of arguments of unbounded increasing height. -/
theorem gram_limit (hh : Tendsto (fun n => E.h (u n)) atTop atTop) (i j : I) :
    Tendsto (fun n => E.gram (u n) i j) atTop (𝓝 (E.limit i j : ℝ)) := by
  have ht := (((E.combination_limit hh (Pi.single i 1 + Pi.single j 1)).sub
    (E.combination_limit hh (Pi.single i 1))).sub
    (E.combination_limit hh (Pi.single j 1))).div_const 2
  simp only [combine_add,combine_single] at ht
  simp only [limit,Matrix.of_apply,Rat.cast_div,Rat.cast_sub,Rat.cast_ofNat]
  apply ht.congr'
  refine Eventually.of_forall fun n => ?_
  simp only [gram,Matrix.of_apply,map_add,LinearMap.add_apply]
  rw [E.symmetric (E.p (u n) j) (E.p (u n) i)]
  ring

end Estimate

end Height
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
