module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Dependent third-kind values · v3.0.2

The only new elliptic-geometry input is a logarithmic derivative on
the open positive oval. The endpoint logarithm is allowed any winding.
Integration and normalization are proved for the actual P and F readings.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Forms Forms.Abel Beta
open scoped Classical

open Set MeasureTheory

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)] {s : D.Selection}

/-- The pole differential on the given real path with residues normalized
as in the compact comparison. -/
def pole (D : Samples J) (i : I) (k : J i) (x : ℝ) : ℂ :=
  xi (D.m i) (D.t i k) x

/-- An algebraic linear combination of pole differentials obtained
by subtracting the rational coordinates of a pole in the basis. -/
def defect (s : D.Selection) (i : I) (k : J i) (x : ℝ) : ℂ :=
  pole D i k x - ∑ b : Fiber s i, (coord s i k b:ℂ) * pole D i b x

/-- The derivative of a lifted logarithm in the principal-divisor comparison. -/
def logarithmic (s : D.Selection) (i : I) (k : J i) (N : ℕ) (c : ℂ) (x : ℝ) : ℂ :=
  N * defect s i k x - c * omega (D.m i) x

/-- Geometric data read on the positive real oval. The divisor of the
pole combination after clearing denominators supplies a rational function.
Its lifted logarithm has this derivative, up to a holomorphic differential.
No value of a third-kind integral occurs in these inputs. -/
structure Differential (s : D.Selection) where
  /-- Positive denominator clearing the marked point relation. -/
  N : ∀ i, J i → ℕ
  /-- Positivity of each denominator. -/
  positive : ∀ i k, 0 < N i k
  /-- Algebraic coefficient of the holomorphic correction. -/
  corr : ∀ i, J i → algebraicClosure ℚ ℂ
  /-- A branch of the logarithm of the rational function along the path. -/
  branch : ∀ i, J i → ℝ → ℂ
  /-- Continuity includes the initial branch point. -/
  continuous : ∀ i k, ContinuousOn (branch i k) (Ico (0:ℝ) 1)
  /-- The differential identity only needs the open oval. -/
  deriv : ∀ i k x, x ∈ Ioo (0:ℝ) 1 →
    HasDerivAt (branch i k) (logarithmic s i k (N i k) (corr i k) x) x
  /-- Exponentiating gives the algebraic quotient of the endpoint values. -/
  algebraic : ∀ i j k, Complex.exp (branch i k (D.t i j) - branch i k 0) ∈
    algebraicClosure ℚ ℂ

omit [∀ i, Fintype (J i)] in
/-- Real integrability passes to the complex coefficient on a closed path. -/
theorem ofReal_integrable {f : ℝ → ℝ} {a b : ℝ} (h : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x => (f x:ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp h.1,Complex.ofRealCLM.integrable_comp h.2⟩

omit [∀ i, Fintype (J i)] in
/-- The polar term itself is integrable through the initial endpoint. -/
theorem pole_integrable (D : Samples J) (i : I) (j k : J i) :
    IntervalIntegrable (pole D i k) volume 0 (D.t i j) :=
  ofReal_integrable (normalized_eq (D.hm i) (Ioo_subset_Icc_self (D.ht i j))
    (Ioo_subset_Icc_self (D.ht i k))).1

omit [∀ i, Fintype (J i)] in
/-- Integration of the polar term produces exactly twice the scaled P. -/
theorem pole_integral (D : Samples J) (i : I) (j k : J i) :
    (∫ x in (0:ℝ)..D.t i j, pole D i k x) =
      2 * scale D i k * value D ⟨i,j,k⟩ := by
  unfold pole
  rw [intervalIntegral.integral_ofReal]
  change (normalized (D.m i) (D.t i j) (D.t i k):ℂ) = _
  rw [(normalized_eq (D.hm i) (Ioo_subset_Icc_self (D.ht i j))
    (Ioo_subset_Icc_self (D.ht i k))).2]
  push_cast
  rfl

/-- Evaluate the derivative on each interval, including both endpoints.
The integral of the holomorphic correction is kept explicit. -/
theorem Differential.integrate (g : Differential s) (i : I) (j k : J i) :
    g.branch i k (D.t i j) - g.branch i k 0 =
      (g.N i k:ℂ) * (2 * scale D i k * value D ⟨i,j,k⟩ -
        ∑ b : Fiber s i, (coord s i k b:ℂ) * (2 * scale D i b * value D ⟨i,j,b⟩)) -
      (g.corr i k:ℂ) * first D i j := by
  let p (b : Fiber s i) (x : ℝ) := (coord s i k b:ℂ) * pole D i b x
  have h (b : Fiber s i) (_ : b ∈ Finset.univ) :
      IntervalIntegrable (p b) volume 0 (D.t i j) :=
    (pole_integrable D i j b).const_mul _
  have hu : IntervalIntegrable (fun x => ∑ b : Fiber s i, p b x) volume 0 (D.t i j) := by
    convert IntervalIntegrable.sum Finset.univ h using 1
    funext x
    rw [Finset.sum_apply]
  have hd : IntervalIntegrable (defect s i k) volume 0 (D.t i j) :=
    (pole_integrable D i j k).sub hu
  have hw := ofReal_integrable (F_eq (D.hm i) (Ioo_subset_Icc_self (D.ht i j))).1
  have hc := (g.continuous i k).mono
    (show Icc (0:ℝ) (D.t i j) ⊆ Ico (0:ℝ) 1 from
      fun _ hx => ⟨hx.1,hx.2.trans_lt (D.ht i j).2⟩)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (D.ht i j).1.le hc
    (fun x hx => g.deriv i k x ⟨hx.1,hx.2.trans (D.ht i j).2⟩)
    ((hd.const_mul (g.N i k:ℂ)).sub (hw.const_mul (g.corr i k:ℂ)))
  rw [← he]
  unfold logarithmic
  rw [intervalIntegral.integral_sub (hd.const_mul _) (hw.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal]
  unfold defect
  rw [intervalIntegral.integral_sub (pole_integrable D i j k) hu,
    intervalIntegral.integral_finsetSum (f := p) h]
  simp only [p,intervalIntegral.integral_const_mul,pole_integral,first,F]

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
