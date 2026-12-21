module

import Batteries.Tactic.Lint
public import OddZeta.V3.IncompleteBetaBasic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A change of variables with a possibly singular lower endpoint · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.IncompleteBeta

open Real Set MeasureTheory Beta.Euler
open scoped Classical


variable {a b s t : ℝ} {q : ℕ}

/-- The positive real q-th root at a nonnegative argument. -/
def radical (q : ℕ) (t : ℝ) : ℝ := t ^ (q : ℝ)⁻¹

/-- The chosen real root has the prescribed q-th power. -/
theorem radical_pow (hq : 0 < q) (ht : 0 ≤ t) : radical q t ^ q = t :=
  rpow_inv_natCast_pow ht hq.ne'

/-- Positive inputs have positive chosen roots. -/
theorem radical_pos (q : ℕ) (ht : 0 < t) : 0 < radical q t := rpow_pos_of_pos ht _

/-- Inputs strictly between zero and one remain there. -/
theorem radical_mem (hq : 0 < q) (ht : t ∈ Ioo (0 : ℝ) 1) :
    radical q t ∈ Ioo (0 : ℝ) 1 := by
  exact ⟨radical_pos _ ht.1,rpow_lt_one ht.1.le ht.2 (by positivity)⟩

/-- The substitution theorem simultaneously gives the integral identity
and actual integrability of the new integrand. Derivatives and the density
identity need only hold on the open interval. -/
theorem substitute (ha : 0 < a) (ht : t ∈ Ioo (0 : ℝ) 1) (hs : 0 < s)
    {f f' g : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 s))
    (hd : ∀ x ∈ Ioo 0 s, HasDerivAt f (f' x) x)
    (hp : ∀ x ∈ Ioo 0 s, 0 ≤ f' x) (hz : f 0 = 0) (hv : f s = t)
    (he : ∀ x ∈ Ioo 0 s, f' x * betaDensity a b (f x) = g x) :
    IntervalIntegrable g volume 0 s ∧ value a b t = ∫ x in (0 : ℝ)..s, g x := by
  have hc' : ContinuousOn f (uIcc 0 s) := by rwa [uIcc_of_le hs.le]
  have hd' : ∀ x ∈ Ioo (min 0 s) (max 0 s), HasDerivAt f (f' x) x := by
    rwa [min_eq_left hs.le,max_eq_right hs.le]
  have hp' : ∀ x ∈ Ioo (min 0 s) (max 0 s), 0 ≤ f' x := by
    rwa [min_eq_left hs.le,max_eq_right hs.le]
  have hh : EqOn (fun x ↦ f' x • (betaDensity a b ∘ f) x) g (uIoo 0 s) := by
    rw [uIoo_of_le hs.le]
    exact fun _ hx ↦ he _ hx
  constructor
  · refine IntervalIntegrable.congr_uIoo ?_ hh
    apply (intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonneg hc' hd' hp').mpr
    rw [hz,hv]
    exact integrable ha ht _
  have h := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg
    (g := betaDensity a b) hc' hd' hp'
  rw [intervalIntegral.integral_congr_uIoo hh,hz,hv] at h
  exact h.symm

end OddZeta.V3.IncompleteBeta
end

#lint+ docBlameThm
