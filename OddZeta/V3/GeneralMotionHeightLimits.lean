module

import Batteries.Tactic.Lint
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Localization.FractionRing

/-! # The determinant argument for a uniform height bound · v3.0.0

Only nonsingularity of the rational limiting matrix is needed.
Its real determinant is the image of the rational one. Entrywise
convergence then rules out arbitrarily high singular specializations.
The estimates for individual integral combinations need not be uniform.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

namespace Height


open Filter
open scoped Topology nonZeroDivisors

/-- A fixed bounded error disappears after division by the argument height. -/
theorem normalized {f h : ℕ → ℝ} {d C : ℝ} (hh : Tendsto h atTop atTop)
    (he : ∀ n, |f n - h n * d| ≤ C) :
    Tendsto (fun n => f n / h n) atTop (𝓝 d) := by
  have hz : Tendsto (fun n => (f n - h n*d) / h n) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero (b := -C) (B := C)
      (Eventually.of_forall fun n => (abs_le.mp (he n)).1)
      (Eventually.of_forall fun n => (abs_le.mp (he n)).2) hh
  rw [← tendsto_sub_nhds_zero_iff]
  apply hz.congr'
  filter_upwards [hh.eventually (eventually_gt_atTop 0)] with n hn
  rw [sub_div,mul_div_cancel_left₀ _ hn.ne']

variable {I : Type} [Fintype I]

/-- Clear all denominators of a nonzero rational vector at once. -/
theorem integral_multiple {v : I → ℚ} (hv : v ≠ 0) :
    ∃ z : I → ℤ, z ≠ 0 ∧ ∃ d : ℚ, (fun i => (z i : ℚ)) = d • v := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) v
  choose z hz using hb
  have he : (fun i => (z i : ℚ)) = ((b.val : ℤ) : ℚ) • v := by
    funext i
    rw [Pi.smul_apply,Int.cast_smul_eq_zsmul]
    exact hz i
  have hn : ((b.val : ℤ) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (nonZeroDivisors.coe_ne_zero b)
  refine ⟨z,fun h => ?_,_,he⟩
  rw [h] at he
  exact (smul_ne_zero hn hv) (he.symm.trans (by funext i; simp))

variable [DecidableEq I]

/-- A rational square matrix with no nonzero integral null vector is nonsingular. -/
theorem det_ne {A : Matrix I I ℚ}
    (h : ∀ z : I → ℤ, z ≠ 0 → A.mulVec (fun i => (z i : ℚ)) ≠ 0) :
    A.det ≠ 0 := by
  intro hz
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  obtain ⟨z,hz,d,hd⟩ := integral_multiple hv
  apply h z hz
  rw [hd,Matrix.mulVec_smul,he,smul_zero]

/-- Entrywise convergence to a nonsingular rational matrix gives eventual
nonsingularity over the reals, with no choice of compact unit sphere. -/
theorem eventually_det {A : Matrix I I ℚ} {M : ℕ → Matrix I I ℝ} (ha : A.det ≠ 0)
    (h : ∀ i j, Tendsto (fun n => M n i j) atTop (𝓝 (A i j : ℝ))) :
    ∀ᶠ n in atTop, (M n).det ≠ 0 := by
  let B := A.map (fun a => (a : ℝ))
  have hb : B.det ≠ 0 := by
    unfold B
    rw [← Rat.cast_det]
    exact Rat.cast_ne_zero.mpr ha
  have ht : Tendsto M atTop (𝓝 B) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h i j
  have hd : Continuous (fun b : Matrix I I ℝ => b.det) := continuous_id.matrix_det
  exact ((hd.tendsto B).comp ht).eventually (eventually_ne_nhds hb)

end Height
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
