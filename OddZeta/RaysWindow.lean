module

import Batteries.Tactic.Lint
public import OddZeta.RaysAverage
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysWindow · v0.3.1

Power errors uniform in a logarithmic delay window.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Ray

open Filter Finset Curve Topology


open Asymptotics Real

variable {A B d : ℕ} {f g : ℕ → ℕ → ℝ}

/-- The exact window is tested with the exponential multiplier itself.
The majorant is independent of the delay, except for a fixed polynomial. -/
def WindowErr (A B d : ℕ) (f : ℕ → ℕ → ℝ) : Prop :=
  ∃ (b : ℕ) (T : ℕ → ℝ), Err d T ∧ ∀ n : ℕ, 0 < n →
    ∀ e : ℕ, multiplier A e ≤ (n:ℝ)^B → |f n e| ≤ (1+(e:ℝ))^b * |T n|

namespace WindowErr

/-- The absolute value preserves power order. -/
theorem absolute {T : ℕ → ℝ} (h : Err d T) : Err d (fun n => |T n|) := by
  obtain ⟨c,hc⟩ := IsBigO.bound h
  apply IsBigO.of_bound c
  simpa only [Real.norm_eq_abs, abs_abs] using hc

/-- Absolute error after evaluating an additional power of the index. -/
theorem mul_pow {T : ℕ → ℝ} (h : Err (d+B) T) :
    Err d (fun n => (n:ℝ)^B*T n) := by
  induction B generalizing T with
  | zero => simpa using h
  | succ B ih =>
    exact (ih h.mul_n).eq (by intro n _; rw [pow_succ, mul_assoc])

/-- Power order is invariant under pointwise identity at positive rows. -/
theorem eq (hf : WindowErr A B d f) (h : ∀ (n : ℕ), 0 < n → ∀ e, f n e = g n e) :
    WindowErr A B d g := by
  obtain ⟨b,T,hT,hf⟩ := hf
  exact ⟨b,T,hT,fun n hn e he => (congrArg abs (h n hn e).symm).le.trans (hf n hn e he)⟩

/-- A simultaneous bound may be weakened to any lower order. -/
theorem weaken (hf : WindowErr A B d f) {d' : ℕ} (h : d' ≤ d) : WindowErr A B d' f := by
  obtain ⟨b,T,hT,hf⟩ := hf
  exact ⟨b,T,hT.weaken h,hf⟩

/-- The zero family obeys every order. -/
theorem zero (A B d : ℕ) : WindowErr A B d (fun _ _ => 0) :=
  ⟨0,_,Err.zero d,by simp⟩

/-- A sum of two simultaneous errors. -/
theorem plus (hf : WindowErr A B d f) (hg : WindowErr A B d g) :
    WindowErr A B d (fun n e => f n e + g n e) := by
  obtain ⟨b,T,hT,hf⟩ := hf
  obtain ⟨c,U,hU,hg⟩ := hg
  refine ⟨b+c,_,(absolute hT).plus (absolute hU),fun n hn e he => ?_⟩
  rw [abs_of_nonneg (add_nonneg (abs_nonneg (T n)) (abs_nonneg (U n))), mul_add]
  apply (abs_add_le _ _).trans
  exact add_le_add ((hf n hn e he).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by simp) (by omega)) (abs_nonneg _)))
    ((hg n hn e he).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by simp) (by omega)) (abs_nonneg _)))

/-- Scalar multiplication has no effect on the exponent. -/
theorem scale (hf : WindowErr A B d f) (a : ℝ) :
    WindowErr A B d (fun n e => a * f n e) := by
  obtain ⟨b,T,hT,hf⟩ := hf
  refine ⟨b,_,hT.scale a,fun n hn e he => ?_⟩
  rw [abs_mul,abs_mul,mul_left_comm _ |a|]
  exact mul_le_mul_of_nonneg_left (hf n hn e he) (abs_nonneg _)

/-- The difference of two simultaneous errors. -/
theorem minus (hf : WindowErr A B d f) (hg : WindowErr A B d g) :
    WindowErr A B d (fun n e => f n e - g n e) :=
  (hf.plus (hg.scale (-1))).eq (by intro n _ e; ring)

/-- Multiplication by the row index consumes one order of decay. -/
theorem mul_n (hf : WindowErr A B (d+1) f) :
    WindowErr A B d (fun n e => (n:ℝ) * f n e) := by
  obtain ⟨b,T,hT,hf⟩ := hf
  refine ⟨b,_,hT.mul_n,fun n hn e he => ?_⟩
  rw [abs_mul,abs_mul,mul_left_comm _ |(n:ℝ)|]
  exact mul_le_mul_of_nonneg_left (hf n hn e he) (abs_nonneg _)

/-- Finite sums use one common polynomial delay cost. -/
theorem sum {ι : Type} (s : Finset ι) (a : ι → ℕ → ℕ → ℝ)
    (hs : ∀ i ∈ s, WindowErr A B d (a i)) :
    WindowErr A B d (fun n e => ∑ i ∈ s, a i n e) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero A B d
  | @insert i s hi ih =>
    have h1 := hs i (mem_insert_self _ _)
    have h2 := ih (fun j hj => hs j (mem_insert_of_mem hj))
    simpa only [sum_insert hi] using h1.plus h2

/-- A high-order error tolerates multiplication by the inverse exponential
on a fixed logarithmic window. -/
theorem restore {T : ℕ → ℝ} {b : ℕ} (hT : Err (d+B) T)
    (hf : ∀ n : ℕ, 0 < n → ∀ e : ℕ, |f n e| ≤ (1+(e:ℝ))^b*T n) :
    WindowErr A B d (fun n e => multiplier A e * f n e) := by
  refine ⟨b,_,mul_pow hT,fun n hn e he => ?_⟩
  rw [abs_mul, abs_mul, abs_of_pos (show 0 < multiplier A e from exp_pos _),
    abs_of_nonneg (show 0 ≤ (n:ℝ)^B by positivity),mul_left_comm _ ((n:ℝ)^B)]
  exact mul_le_mul he ((hf n hn e).trans (mul_le_mul_of_nonneg_left
    (le_abs_self _) (by positivity))) (abs_nonneg _) (by positivity)

/-- A polynomially bounded scaled Taylor coefficient can multiply an
ordinary error of the same order. -/
theorem coeff {T : ℕ → ℝ} (hT : Err d T) {u : ℕ → ℝ → ℝ}
    (H : Regular A u) (i : ℕ) :
    WindowErr A B d (fun n e => multiplier A e * coefficient A u e i * T n) := by
  obtain ⟨C,hC,h⟩ := H.coefficient_bound i
  refine ⟨i+1,_,hT.scale C,fun n _ e _ => ?_⟩
  rw [abs_mul,abs_mul C,abs_of_nonneg hC,← mul_assoc,mul_comm _ C]
  exact mul_le_mul_of_nonneg_right (h e) (abs_nonneg _)

/-- Explicit simultaneous bound on every sufficiently large positive row. -/
theorem bound (hf : WindowErr A B d f) :
    ∃ (K : ℝ) (b : ℕ), ∀ᶠ n : ℕ in atTop, ∀ e : ℕ, multiplier A e ≤ (n:ℝ)^B →
      |f n e| ≤ K*(1+(e:ℝ))^b*eps n^d := by
  obtain ⟨b,T,hT,hf⟩ := hf
  obtain ⟨K,hK⟩ := IsBigO.bound hT
  refine ⟨K,b,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),hK] with n hn h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg
    (show 0 ≤ eps n ^ d by unfold eps; positivity)] at h
  intro e he
  rw [mul_comm K, mul_assoc]
  exact (hf n hn e he).trans (mul_le_mul_of_nonneg_left h (by positivity))

/-- At delay zero this is the usual power estimate. -/
theorem initial (hf : WindowErr A B d f) : Err d (fun n => f n 0) := by
  obtain ⟨b,T,hT,hf⟩ := hf
  apply (absolute hT).dom
  intro n hn
  have h : multiplier A 0 ≤ (n:ℝ)^B := by
    rw [multiplier, Nat.cast_zero, zero_mul, exp_zero]
    exact one_le_pow₀ (Nat.one_le_cast.mpr hn)
  simpa using hf n hn 0 h

end WindowErr

end OddZeta.Asym.Ray
end

#lint+ docBlameThm
