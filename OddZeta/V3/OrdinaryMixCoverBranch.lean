module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixCoverTrace
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixCoverBranch · v3.0.0

Polynomial expressions along a real segment and reduction of a smooth
branch near that segment to the global curve-period test.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Cover

open Polynomial

/-- A polynomial with algebraic coefficients, evaluated on the real line. -/
def Poly (f : ℝ → ℂ) : Prop := ∃ p : R, ∀ t : ℝ, aeval (t:ℂ) p = f t

namespace Poly

variable {f g : ℝ → ℂ}

/-- Constants from the algebraic numbers. -/
theorem const {a : ℂ} (ha : a ∈ AlgNumbers) : Poly (fun _ => a) :=
  ⟨C (⟨a,ha⟩:AlgNumbers),fun _ => aeval_C _ _⟩

/-- The parameter itself. -/
theorem param : Poly (fun t => (t:ℂ)) := ⟨X,fun _ => aeval_X _⟩

/-- Closure under addition. -/
theorem add (hf : Poly f) (hg : Poly g) : Poly (fun t => f t + g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q,fun t => by rw [map_add,hp,hq]⟩

/-- Closure under subtraction. -/
theorem sub (hf : Poly f) (hg : Poly g) : Poly (fun t => f t - g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p-q,fun t => by rw [map_sub,hp,hq]⟩

/-- Closure under multiplication. -/
theorem mul (hf : Poly f) (hg : Poly g) : Poly (fun t => f t * g t) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q,fun t => by rw [map_mul,hp,hq]⟩

/-- Closure under nonnegative powers. -/
theorem pow (hf : Poly f) (n : ℕ) : Poly (fun t => f t ^ n) := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨p^n,fun t => by rw [map_pow,hp]⟩

/-- Smooth evaluation of a polynomial. -/
theorem smooth (hf : Poly f) : ContDiff ℝ 1 f := by
  obtain ⟨p,hp⟩ := hf
  rw [← show (fun t : ℝ => aeval (t:ℂ) p) = f from funext hp]
  exact poly_smooth Complex.ofRealCLM.contDiff p

/-- Algebraic input gives algebraic output. -/
theorem eval (hf : Poly f) {t : ℝ} (ht : (t:ℂ) ∈ AlgNumbers) : f t ∈ AlgNumbers := by
  obtain ⟨p,hp⟩ := hf
  rw [← hp]
  exact poly_alg ht p

end Poly

/-- Real polynomial expressions with algebraic coefficients. -/
def RealPoly (f : ℝ → ℝ) : Prop := Poly (fun t => (f t:ℂ))

namespace RealPoly

variable {f g : ℝ → ℝ}

/-- Constants with an algebraic complex image. -/
theorem const {a : ℝ} (ha : (a:ℂ) ∈ AlgNumbers) : RealPoly (fun _ => a) := Poly.const ha

/-- Constant one. -/
theorem one : RealPoly (fun _ => 1) := const (by rw [Complex.ofReal_one]; exact one_mem _)

/-- The real parameter. -/
theorem param : RealPoly id := Poly.param

/-- Sums of real polynomial functions. -/
theorem add (hf : RealPoly f) (hg : RealPoly g) : RealPoly (fun t => f t + g t) := by
  simpa only [RealPoly,Complex.ofReal_add] using (Poly.add hf hg)

/-- Differences of real polynomial functions. -/
theorem sub (hf : RealPoly f) (hg : RealPoly g) : RealPoly (fun t => f t - g t) := by
  simpa only [RealPoly,Complex.ofReal_sub] using (Poly.sub hf hg)

/-- Products of real polynomial functions. -/
theorem mul (hf : RealPoly f) (hg : RealPoly g) : RealPoly (fun t => f t * g t) := by
  simpa only [RealPoly,Complex.ofReal_mul] using (Poly.mul hf hg)

/-- Powers of real polynomial functions. -/
theorem pow (hf : RealPoly f) (n : ℕ) : RealPoly (fun t => f t ^ n) := by
  simpa only [RealPoly,Complex.ofReal_pow] using (Poly.pow hf n)

/-- Finite sums, including the geometric polynomials at a branch point. -/
theorem sum {ι : Type} (S : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i, RealPoly (F i)) :
    RealPoly (fun t => ∑ i ∈ S, F i t) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact const (by simp)
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

/-- Smoothness as a real function. -/
theorem smooth (hf : RealPoly f) : ContDiff ℝ 1 f :=
  Complex.reCLM.contDiff.comp (Poly.smooth hf)

/-- Algebraic value at every algebraic real parameter. -/
theorem eval (hf : RealPoly f) {t : ℝ} (ht : (t:ℂ) ∈ AlgNumbers) :
    (f t:ℂ) ∈ AlgNumbers := Poly.eval hf ht

end RealPoly

/-- A branch needs to be regular only on an open neighborhood of the
chosen segment. The global extension ensures the original field definition
is met exactly. -/
theorem branch {m : ℕ} (hm : 0 < m) {P Q u : ℝ → ℂ} (hP : Poly P) (hQ : Poly Q)
    (k : ℕ) {U : Set ℝ} (ho : IsOpen U) (hi : Set.Icc (0:ℝ) 1 ⊆ U)
    (hu : ∀ t ∈ U, ContDiffAt ℝ 1 u t) (hn : ∀ t ∈ U, u t ≠ 0)
    (he : ∀ t ∈ U, u t^m = P t) :
    (∫ t in (0:ℝ)..1, Q t / u t ^ k) ∈ curvePeriodField := by
  obtain ⟨p,hp⟩ := hP
  obtain ⟨q,hq⟩ := hQ
  obtain ⟨f,hf,hU,hf'⟩ := extend_segment ho hi
  let s := fun t => (f t:ℂ)
  have hs : ContDiff ℝ 1 s := Complex.ofRealCLM.contDiff.comp hf
  have hv : ContDiff ℝ 1 (fun t => u (f t)) :=
    contDiff_iff_contDiffAt.mpr fun t => (hu _ (hU t)).comp t hf.contDiffAt
  have h₀ : s 0 ∈ AlgNumbers := by
    have hz : f 0 = 0 := (hf' 0 ⟨le_rfl,zero_le_one⟩).eq_of_nhds
    simp [s,hz]
  have h₁ : s 1 ∈ AlgNumbers := by
    have hz : f 1 = 1 := (hf' 1 ⟨zero_le_one,le_rfl⟩).eq_of_nhds
    simp [s,hz]
  have H := integral_mem hm p q k hs hv (fun t => hn _ (hU t))
    (fun t => (he _ (hU t)).trans (hp _).symm) h₀ h₁
  refine Eq.mpr (congrArg (fun z : ℂ => z ∈ curvePeriodField) ?_) H
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  have hft : f t = t := (hf' t ht).eq_of_nhds
  have hs' : s =ᶠ[𝓝 t] Complex.ofReal :=
    (hf' t ht).fun_comp Complex.ofReal
  have hd : deriv s t = 1 := by
    rw [hs'.deriv_eq]
    exact (Complex.ofRealCLM.hasDerivAt).deriv
  dsimp only
  rw [hd,mul_one]
  unfold s
  rw [hft,hq]

end Cover

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
