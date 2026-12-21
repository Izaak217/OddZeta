module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionHeightRank
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! # A uniform threshold for all endomorphisms · v3.0.0

Uniformity follows from the openness of matrix nonsingularity.
The threshold detects no particular numerical example without
additional estimates.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

namespace Height

open Filter
open scoped Topology

variable {I T U : Type} [Fintype I] [deI : DecidableEq I] [AddCommGroup U] [muU : Module ℚ U]

namespace Estimate

variable (E : Estimate I T U)

/-- At a nonsingular specialization no rational endomorphism combination vanishes. -/
theorem independent {t : T} (hd : (E.gram t).det ≠ 0) : LinearIndependent ℚ (E.p t) := by
  apply Fintype.linearIndependent_iff.mpr
  intro z hz i
  by_contra hn
  have hx : (fun j => (z j : ℝ)) ≠ 0 := by
    intro h
    exact hn (Rat.cast_eq_zero.mp (congrFun h i))
  apply hd
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨_,hx,?_⟩
  funext j
  rw [E.mul_vector,hz,map_zero,zero_div]
  rfl

omit deI in
/-- The single height threshold works simultaneously for all nonzero
rational endomorphisms, even with different individual error bounds. -/
theorem uniform :
    ∃ H : ℝ, ∀ t, H ≤ E.h t → LinearIndependent ℚ (E.p t) := by
  classical
  by_contra! hn
  choose v hv hp using hn
  let u := fun n : ℕ => v (n : ℝ)
  have hh : Tendsto (fun n => E.h (u n)) atTop atTop :=
    tendsto_atTop_mono (fun n => hv (n : ℝ)) tendsto_natCast_atTop_atTop
  obtain ⟨n,hn⟩ := (eventually_det (M := fun n => E.gram (u n))
    (E.limit_nonsingular hh) (E.gram_limit hh)).exists
  exact hp (n : ℝ) (E.independent hn)

end Estimate

end Height
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
