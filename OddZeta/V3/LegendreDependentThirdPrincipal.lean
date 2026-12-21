module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdClearing
public import OddZeta.V3.LegendreDependentThirdReduction
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Dependent third-kind values · v3.0.2

A normalized positive rational function along the bounded oval gives
the logarithm comparison. The geometric input names the integral
clearing, the holomorphic correction and the actual endpoint evaluations.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Forms Forms.Abel Beta
open scoped Classical

open Set

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)] {s : D.Selection}
variable {C : ∀ i k, Clearing s i k}

/-- One admissible clearing for every pole, constructed in the marked group. -/
def clearings (s : D.Selection) (i : I) (k : J i) : Clearing s i k :=
  Classical.choice (clearing_exists s i k)

/-- Data supplied by the principal divisor criterion and the holomorphic
differential comparison, restricted to the bounded oval. The input has
no logarithms and no integral values. -/
structure Principal (C : ∀ i k, Clearing s i k) where
  /-- The normalized function on the oval. -/
  f : ∀ i, J i → ℝ → ℝ
  /-- The constant factor has been fixed at the starting point. -/
  initial : ∀ i k, f i k 0 = 1
  /-- The divisor has no support on the path. -/
  positive : ∀ i k x, x ∈ Ico (0:ℝ) 1 → 0 < f i k x
  /-- Continuity at the initial branch point is included. -/
  continuous : ∀ i k, ContinuousOn (f i k) (Ico (0:ℝ) 1)
  /-- Actual evaluations at the marked endpoints are algebraic. -/
  algebraic : ∀ i j k, (f i k (D.t i j):ℂ) ∈ algebraicClosure ℚ ℂ
  /-- The coefficient of the holomorphic differential. -/
  corr : ∀ i, J i → algebraicClosure ℚ ℂ
  /-- The pole combination is compared as a differential, before integration. -/
  deriv : ∀ i k x, x ∈ Ioo (0:ℝ) 1 →
    HasDerivAt (fun a => (f i k a:ℂ))
      (logarithmic s i k (C i k).N (corr i k) x * (f i k x:ℂ)) x

/-- Positivity allows the principal logarithm everywhere on the path. -/
theorem Principal.slit (f : Principal C) (i : I) (k : J i) {x : ℝ}
    (hx : x ∈ Ico (0:ℝ) 1) : (f.f i k x:ℂ) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (f.positive i k x hx))

/-- The exponential of the log difference is the actual normalized evaluation. -/
theorem Principal.endpoint (f : Principal C) (i : I) (j k : J i) :
    Complex.exp (Complex.log (f.f i k (D.t i j)) - Complex.log (f.f i k 0)) =
      (f.f i k (D.t i j):ℂ) := by
  rw [f.initial,Complex.ofReal_one,Complex.log_one,sub_zero,Complex.exp_log]
  exact Complex.slitPlane_ne_zero (f.slit i k (Ioo_subset_Ico_self (D.ht i j)))

/-- Derive the lifted logarithmic branch, including continuity at zero. -/
def Principal.differential (f : Principal C) : Differential s where
  N i k := (C i k).N
  positive i k := (C i k).positive
  corr := f.corr
  branch i k x := Complex.log (f.f i k x)
  continuous i k := (Complex.continuous_ofReal.comp_continuousOn (f.continuous i k)).clog
    (fun _ hx => f.slit i k hx)
  deriv i k x hx := by
    have hs := f.slit i k (Ioo_subset_Ico_self hx)
    have hd := (f.deriv i k x hx).clog_real hs
    rwa [mul_div_cancel_right₀ _ (Complex.slitPlane_ne_zero hs)] at hd
  algebraic i j k := by
    rw [f.endpoint]
    exact f.algebraic i j k

/-- Formula for the logarithm table without implicit branch variables. -/
theorem Principal.logarithm (f : Principal C) (p : Square J) :
    f.differential.L p = Complex.log (f.f p.1 p.2.2 (D.t p.1 p.2.1)) /
      (2 * (C p.1 p.2.2).N) := by
  have he : f.differential.ratio p = (f.f p.1 p.2.2 (D.t p.1 p.2.1):ℂ) :=
    f.endpoint _ _ _
  rw [Differential.L,he]
  rfl

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
