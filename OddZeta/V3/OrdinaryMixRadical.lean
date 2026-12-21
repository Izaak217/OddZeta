module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixCoverBranch
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixRadical · v3.0.0

Ordinary real segments with a square radical or a positive radical
of arbitrary order.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Cover

open Real

/-- The branch √P times a nonzero algebraic polynomial, including complex
factors in a third-kind differential. The polynomial of the cover is P E². -/
theorem sqrt_mem {P : ℝ → ℝ} {E Q : ℝ → ℂ} (hP : RealPoly P)
    (hE : Poly E) (hQ : Poly Q)
    (hp : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < P t) (he : ∀ t ∈ Set.Icc (0:ℝ) 1, E t ≠ 0) :
    (∫ t in (0:ℝ)..1, Q t / ((√(P t):ℂ) * E t)) ∈ curvePeriodField := by
  let U := {t | 0 < P t} ∩ {t | E t ≠ 0}
  have ho : IsOpen U := (isOpen_lt continuous_const hP.smooth.continuous).inter
    (isOpen_ne_fun hE.smooth.continuous continuous_const)
  let u := fun t => (√(P t):ℂ) * E t
  have hu : ∀ t ∈ U, ContDiffAt ℝ 1 u t := by
    intro t ht
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp t
      (hP.smooth.contDiffAt.sqrt ht.1.ne')).mul hE.smooth.contDiffAt
  have hn : ∀ t ∈ U, u t ≠ 0 := fun _ ht =>
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr ht.1).ne') ht.2
  have hf := branch (show 0 < 2 by decide) (Poly.mul hP (hE.pow 2)) hQ 1 ho
    (fun t ht => ⟨hp t ht,he t ht⟩) hu hn (by
      intro t ht
      unfold u
      rw [mul_pow,← Complex.ofReal_pow,sq_sqrt ht.1.le])
  simpa only [pow_one,u] using hf

/-- The real version with a rational function multiplying the radical. -/
theorem sqrt_real {P E Q : ℝ → ℝ} (hP : RealPoly P) (hE : RealPoly E) (hQ : RealPoly Q)
    (hp : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < P t) (he : ∀ t ∈ Set.Icc (0:ℝ) 1, E t ≠ 0) :
    (((∫ t in (0:ℝ)..1, Q t / (√(P t) * E t)):ℝ):ℂ) ∈ curvePeriodField := by
  rw [← intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_div,Complex.ofReal_mul]
  exact sqrt_mem hP hE hQ hp (fun t ht => Complex.ofReal_ne_zero.mpr (he t ht))

/-- Real inverse powers of arbitrary positive radicals. Here the chart
can in particular use the substitution for rational beta arguments from
Darling, Prop. 3, Hexagon 2612.02173v1. -/
theorem radical {P Q : ℝ → ℝ} (hP : RealPoly P) (hQ : RealPoly Q)
    (hp : ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < P t) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (((∫ t in (0:ℝ)..1, Q t / (P t ^ ((m:ℝ)⁻¹)) ^ k):ℝ):ℂ) ∈ curvePeriodField := by
  let U := {t | 0 < P t}
  have ho : IsOpen U := isOpen_lt continuous_const hP.smooth.continuous
  let u := fun t => (P t ^ ((m:ℝ)⁻¹) : ℝ)
  have hu : ∀ t ∈ U, ContDiffAt ℝ 1 (fun t => (u t:ℂ)) t := by
    intro t ht
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp t
      (hP.smooth.contDiffAt.rpow_const_of_ne (show P t ≠ 0 from ne_of_gt ht))
  have hn : ∀ t ∈ U, (u t:ℂ) ≠ 0 := fun _ ht =>
    Complex.ofReal_ne_zero.mpr (rpow_pos_of_pos ht _).ne'
  rw [← intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_div,Complex.ofReal_pow]
  exact branch hm hP hQ k ho (fun t ht => hp t ht) hu hn (by
    intro t ht
    rw [← Complex.ofReal_pow]
    exact congrArg Complex.ofReal (rpow_inv_natCast_pow (le_of_lt ht) hm.ne'))

end Cover

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
