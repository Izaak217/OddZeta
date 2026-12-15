module

import Batteries.Tactic.Lint
public import OddZeta.RaysLaw
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp

/-! # OddZeta.RaysRegular · v0.3.1

Uniform bounds for the shifted test and its derivative near the ray center.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Ray

open Filter Finset Curve Topology


open Kernel Set Real

variable {A k : ℕ}

/-- Compact control of every fixed derivative of the unshifted test.
The interval stays strictly inside the positive half-line. -/
theorem jet_bound (hA : 0 < A) (k i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |x-point A| ≤ point A/2 →
      |iteratedDeriv i (g k) x| ≤ C := by
  have h := point_pos hA
  have hc : ContinuousOn (iteratedDeriv i (g k)) (Ioi 0) := by
    apply ((g_smooth k).continuousOn_iteratedDerivWithin (m := i) le_top
      isOpen_Ioi.uniqueDiffOn).congr
    intro x hx
    exact (iteratedDerivWithin_of_isOpen isOpen_Ioi hx).symm
  have hh : Icc (point A/2) (point A + point A/2) ⊆ Ioi 0 :=
    fun _ hx => lt_of_lt_of_le (by positivity) hx.1
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.mono hh)
  refine ⟨|C|, abs_nonneg _, fun x hx => ?_⟩
  rw [abs_le] at hx
  rw [← Real.norm_eq_abs]
  exact (hC x ⟨by linarith,by linarith⟩).trans (le_abs_self _)

/-- The exponential tilt has polynomial derivative cost at the shifted
center and a bounded exponential factor everywhere on the local interval. -/
theorem tilt_jet_bound (hA : 0 < A) (k d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e : ℕ) (x : ℝ), |x-point A| ≤ point A/2 →
      |iteratedDeriv d (tilt e (g k)) x| ≤ C * (1+(e:ℝ))^d * exp (-(e*x)) := by
  choose M hM hb using jet_bound hA k
  let C := ∑ j ∈ range (d+1), (d.choose j:ℝ) * M (d-j)
  refine ⟨C,sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (hM _)),?_⟩
  intro e x hx
  have hxp : 0 < x := by
    have ha := point_pos hA
    have h := (abs_le.mp hx).1
    linarith
  have h1 : ContDiffAt ℝ d (fun t : ℝ => exp (-(e:ℝ)*t)) x := by fun_prop
  have h2 : ContDiffAt ℝ d (g k) x :=
    (((g_smooth k).of_le le_top) x hxp).contDiffAt (isOpen_Ioi.mem_nhds hxp)
  have ht : tilt e (g k) = (fun t : ℝ => exp (-(e:ℝ)*t)) * g k := by
    funext t
    simp [tilt]
  rw [ht, iteratedDeriv_mul h1 h2]
  unfold C
  rw [Finset.sum_mul,Finset.sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  have hd : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hp : (e:ℝ)^i ≤ (1+(e:ℝ))^d :=
    (pow_le_pow_left₀ (by positivity) (by linarith : (e:ℝ) ≤ 1+e) i).trans
      (pow_le_pow_right₀ (by simp) hd)
  rw [iteratedDeriv_exp_const_mul,abs_mul,abs_mul,abs_mul,abs_pow,abs_neg,
    abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos (exp_pos _), neg_mul]
  calc
    _ ≤ (d.choose i:ℝ) * ((1+(e:ℝ))^d * exp (-(e*x))) * M (d-i) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hp (exp_pos _).le) (Nat.cast_nonneg _))
        (hb _ _ hx) (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- A uniform class for the two families integrated in the mean identity.
The exponential in the jet bound will cancel at the center. -/
structure Regular (A : ℕ) (f : ℕ → ℝ → ℝ) : Prop where
  /-- Positive left endpoint. -/
  pos : 0 < A
  /-- Smoothness on the open half-line. -/
  smooth : ∀ e, ContDiffOn ℝ ⊤ (f e) (Ioi 0)
  /-- A common polynomial growth bound, with at most one delay factor. -/
  globalBound : ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (e : ℕ) (t : ℝ), 0 < t →
    |f e t| ≤ C * (1+(e:ℝ)) * (max 1 |t-point A|)^m
  /-- Bounded derivatives on a fixed compact neighborhood of the center. -/
  localBound : ∀ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (e : ℕ) (t : ℝ), |t-point A| ≤ point A/2 →
    |iteratedDeriv d (f e) t| ≤ C * (1+(e:ℝ))^(d+1) * exp (-(e*t))

/-- Exponential tilting does not increase absolute values at positive arguments. -/
theorem tilt_le (e : ℕ) (f : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    |tilt e f t| ≤ |f t| := by
  rw [tilt, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

/-- The first shifted family has all the uniform bounds. -/
theorem regular_test (hA : 0 < A) (hk : 0 < k) :
    Regular A (fun e => tilt e (g k)) := by
  refine ⟨hA, fun e => tilt_smooth e (g_smooth k),?_,?_⟩
  · obtain ⟨d,C,hC,h⟩ := growth_at (point A) (g_growth hk)
    refine ⟨d,C,hC,fun e t ht => (tilt_le _ _ ht).trans ((h t ht).trans ?_)⟩
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC (by simp)) (by positivity)
  intro d
  obtain ⟨C,hC,h⟩ := tilt_jet_bound hA k d
  refine ⟨C,hC,fun e t ht => (h e t ht).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by simp) (Nat.le_succ _)) hC) (exp_pos _).le

/-- Derivation costs one extra power of the delay. -/
theorem regular_deriv (hA : 0 < A) (hk : 0 < k) :
    Regular A (fun e => deriv (tilt e (g k))) := by
  refine ⟨hA, fun e => (tilt_smooth e (g_smooth k)).deriv_of_isOpen isOpen_Ioi le_top,?_,?_⟩
  · have hg : Growth (fun x => |deriv (g k) x| + |g k x|) :=
      ((g_deriv_growth hk).mono (fun _ _ => (abs_abs _).le)).add
        ((g_growth hk).mono (fun _ _ => (abs_abs _).le))
    obtain ⟨d,C,hC,h⟩ := growth_at (point A) hg
    refine ⟨d,C,hC,fun e t ht => ?_⟩
    rw [tilt_deriv _ _ ht]
    have h' := h t ht
    rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at h'
    apply (abs_sub _ _).trans
    rw [abs_mul (e : ℝ) _, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) e)]
    calc
      _ ≤ |deriv (g k) t| + (e:ℝ) * |g k t| := add_le_add (tilt_le _ _ ht)
        (mul_le_mul_of_nonneg_left (tilt_le _ _ ht) (Nat.cast_nonneg _))
      _ ≤ (|deriv (g k) t| + |g k t|) * (1+(e:ℝ)) := by
        nlinarith [abs_nonneg (g k t), mul_nonneg (Nat.cast_nonneg (α := ℝ) e)
          (abs_nonneg (deriv (g k) t))]
      _ ≤ C * (max 1 |t-point A|)^d * (1+(e:ℝ)) :=
        mul_le_mul_of_nonneg_right h' (by positivity)
      _ = _ := by ring
  intro d
  simpa only [iteratedDeriv_succ'] using tilt_jet_bound hA k (d+1)

end OddZeta.Asym.Ray
end

#lint+ docBlameThm
