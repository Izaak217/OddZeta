module

import Batteries.Tactic.Lint
public import OddZeta.Moments
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum
public import OddZeta.PolynomialDivision
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.IntervalCases
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Floor

/-! # OddZeta.Expansion · v0.2.0 -/

@[expose] public section

/-! ## Polynomial control of the test function and its derivative (§4) -/

namespace OddZeta.Asym

open Real Finset

/-- A polynomial bound on the whole positive half-line. -/
def Growth (f : ℝ → ℝ) : Prop :=
  ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x : ℝ, 0 < x →
    |f x| ≤ C * (max 1 |x-center|)^d

variable {f h : ℝ → ℝ}

/-- Constants have polynomial growth. -/
theorem Growth.const (a : ℝ) : Growth (fun _ => a) :=
  ⟨0, |a|, abs_nonneg _, by simp⟩

/-- The centered coordinate has linear growth. -/
theorem Growth.shift : Growth (fun x => x-center) := by
  refine ⟨1, 1, zero_le_one, fun x _ => ?_⟩
  simpa only [pow_one, one_mul] using (le_max_right (1:ℝ) |x-center|)

/-- Domination on positive arguments suffices. -/
theorem Growth.mono (hh : Growth h) (hf : ∀ x, 0 < x → |f x| ≤ |h x|) : Growth f := by
  obtain ⟨d,C,hC,hb⟩ := hh
  exact ⟨d,C,hC,fun x hx => (hf x hx).trans (hb x hx)⟩

/-- Addition preserves polynomial growth. -/
theorem Growth.add (hf : Growth f) (hh : Growth h) : Growth (fun x => f x + h x) := by
  obtain ⟨d,C,hC,hf⟩ := hf
  obtain ⟨e,D,hD,hh⟩ := hh
  refine ⟨d+e,C+D,add_nonneg hC hD, fun x hx => ?_⟩
  rw [add_mul]
  refine (abs_add_le _ _).trans (add_le_add ((hf x hx).trans ?_) ((hh x hx).trans ?_))
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) (by omega)) hC
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) (by omega)) hD

/-- Multiplication preserves polynomial growth. -/
theorem Growth.mul (hf : Growth f) (hh : Growth h) : Growth (fun x => f x * h x) := by
  obtain ⟨d,C,hC,hf⟩ := hf
  obtain ⟨e,D,hD,hh⟩ := hh
  refine ⟨d+e,C*D,mul_nonneg hC hD,fun x hx => ?_⟩
  rw [abs_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (hf x hx) (hh x hx) (abs_nonneg _) (by positivity)

/-- Subtraction preserves polynomial growth. -/
theorem Growth.sub (hf : Growth f) (hh : Growth h) : Growth (fun x => f x - h x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add ((Growth.const (-1)).mul hh)

/-- Powers have polynomial growth. -/
theorem Growth.pow (hf : Growth f) (d : ℕ) : Growth (fun x => f x ^ d) := by
  induction d with
  | zero => simpa using Growth.const 1
  | succ d ih => simpa only [pow_succ] using ih.mul hf

/-- Finite sums have polynomial growth. -/
theorem Growth.sum {ι : Type} (s : Finset ι) (a : ι → ℝ → ℝ)
    (hs : ∀ i ∈ s, Growth (a i)) : Growth (fun x => ∑ i ∈ s, a i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Growth.const 0
  | @insert i s hi ih =>
    simpa only [sum_insert hi] using
      (hs i (mem_insert_self _ _)).add (ih (fun j hj => hs j (mem_insert_of_mem hj)))

/-- The uncentered variable is also a test function. -/
theorem Growth.coordinate : Growth (fun x => x) := by
  simpa using Growth.shift.add (Growth.const center)

/-- The logarithmic center lies in the interior of the domain. -/
theorem center_pos : 0 < center := mul_pos (by norm_num) (log_pos (by norm_num))

/-- The denominator is positive away from zero. -/
theorem denominator_pos {t : ℝ} (ht : 0 < t) : 0 < 1 - exp (-t) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))

/-- Smoothness is only needed on the open positive half-line. -/
theorem g_smooth (k : ℕ) : ContDiffOn ℝ ⊤ (g k) (Set.Ioi 0) := by
  exact (contDiffOn_id.pow k).div (contDiffOn_const.sub contDiffOn_id.neg.exp)
    (fun _ hx => (denominator_pos hx).ne')

/-- Derivative at positive arguments of the factor with removable singularity. -/
theorem g_one_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (g 1) ((1-exp (-t) - t*exp (-t))/(1-exp (-t))^2) t := by
  have he : HasDerivAt (fun t : ℝ => 1-exp (-t)) (exp (-t)) t := by
    simpa using ((hasDerivAt_id' t).neg.exp).const_sub 1
  rw [show g 1 = (fun x => x) / (fun x => 1 - exp (-x)) from by funext x; simp [g]]
  simpa only [one_mul] using
    (hasDerivAt_id' t).div he (denominator_pos ht).ne'

/-- Elementary exponential inequality controlling the small-argument regime. -/
theorem exp_shift_bound (t : ℝ) : (t+1)*exp (-t) ≤ 1 := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
  exact add_one_le_exp _

/-- The basic factor grows at most linearly. -/
theorem g_one_growth : Growth (g 1) := by
  refine (Growth.coordinate.add (Growth.const 1)).mono ?_
  intro t ht
  have h := denominator_pos ht
  rw [g, pow_one, abs_of_pos (by positivity), abs_of_pos (by positivity),
    div_le_iff₀ h]
  linarith [exp_shift_bound t]

/-- Uniform bound for the derivative, including arbitrarily small positive t. -/
theorem g_one_deriv_growth : Growth (deriv (g 1)) := by
  refine (Growth.const 1).mono ?_
  intro t ht
  rw [(g_one_deriv ht).deriv, abs_one]
  have hp : 0 < (1-exp (-t))^2 := pow_pos (denominator_pos ht) _
  have hn : 0 ≤ 1-exp (-t)-t*exp (-t) := by linarith [exp_shift_bound t]
  rw [abs_of_nonneg (div_nonneg hn hp.le), div_le_one hp]
  linarith [mul_le_mul_of_nonneg_left (add_one_le_exp (-t)) (exp_pos (-t)).le]

/-- Factorization at every positive order. -/
theorem g_succ (k : ℕ) : g (k+1) = fun t => t^k * g 1 t := by
  funext t
  rw [g, g, pow_succ, pow_one, mul_div_assoc]

/-- Polynomial growth for all the admissible orders. -/
theorem g_growth {k : ℕ} (hk : 0 < k) : Growth (g k) := by
  obtain _ | k := k
  · omega
  rw [g_succ]
  exact (Growth.coordinate.pow k).mul g_one_growth

/-- Polynomial growth of the first derivative at all admissible orders. -/
theorem g_deriv_growth {k : ℕ} (hk : 0 < k) : Growth (deriv (g k)) := by
  obtain _ | k := k
  · omega
  rw [g_succ]
  refine ((((Growth.const (k:ℝ)).mul (Growth.coordinate.pow (k-1))).mul g_one_growth).add
    ((Growth.coordinate.pow k).mul g_one_deriv_growth)).mono ?_
  intro t ht
  have he := (g_one_deriv ht).differentiableAt
  rw [deriv_fun_mul (by fun_prop) he, deriv_fun_pow (hasDerivAt_id' t).differentiableAt,
    (hasDerivAt_id' t).deriv, mul_one]

end OddZeta.Asym

/-! ## Taylor remainders on the whole positive half-line (§4) -/

namespace OddZeta.Asym

open Finset Filter Asymptotics Real
open scoped Topology

/-- Taylor coefficient of order i at the limiting center. -/
noncomputable def coeff (f : ℝ → ℝ) (i : ℕ) : ℝ :=
  iteratedDeriv i f center / i.factorial

/-- Taylor polynomial through degree d. -/
noncomputable def taylor (f : ℝ → ℝ) (d : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ range (d+1), coeff f i * (x-center)^i

/-- This expression is the usual Taylor polynomial on the open domain. -/
theorem taylor_eq (f : ℝ → ℝ) (d : ℕ) (x : ℝ) :
    taylorWithinEval f d (Set.Ioi 0) center x = taylor f d x := by
  rw [taylor_within_apply, taylor]
  refine sum_congr rfl ?_
  intro i _
  rw [iteratedDerivWithin_of_isOpen isOpen_Ioi (show center ∈ Set.Ioi 0 from center_pos),
    smul_eq_mul, coeff]
  ring

/-- Polynomial growth of the Taylor polynomial at every fixed degree. -/
theorem taylor_growth (f : ℝ → ℝ) (d : ℕ) : Growth (taylor f d) := by
  unfold taylor
  exact Growth.sum _ _ fun i _ => (Growth.const (coeff f i)).mul (Growth.shift.pow i)

/-- Continuity of the polynomial. -/
theorem taylor_continuous (f : ℝ → ℝ) (d : ℕ) : Continuous (taylor f d) := by
  unfold taylor
  fun_prop

/-- The local remainder is bounded by the last order directly from Peano's theorem. -/
theorem taylor_local {f : ℝ → ℝ} (hf : ContDiffOn ℝ ⊤ f (Set.Ioi 0)) (d : ℕ) :
    ∃ δ > 0, ∀ x : ℝ, |x-center| < δ →
      |f x - taylor f d x| ≤ |x-center|^d := by
  have he := (taylor_isLittleO (convex_Ioi (0:ℝ))
    (show center ∈ Set.Ioi 0 from center_pos) (hf.of_le (le_top : (d : WithTop ℕ∞) ≤ ⊤))).def
      (show (0:ℝ) < 1 by exact zero_lt_one)
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Ioi.mem_nhds center_pos)] at he
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨δ, hδ, ?_⟩
  intro x hx
  simpa only [Real.norm_eq_abs, one_mul, abs_pow, taylor_eq] using
    h (show dist x center < δ by rwa [Real.dist_eq])

/-- A local even-power error and polynomial growth imply domination by
two even powers globally. No derivative at zero is used. -/
theorem global_even_bound {r : ℝ → ℝ} (hr : Growth r) (d : ℕ)
    (hs : ∃ δ > 0, ∀ x : ℝ, |x-center| < δ → |r x| ≤ |x-center|^(2*d)) :
    ∃ (m : ℕ) (C : ℝ), d ≤ m ∧ 0 ≤ C ∧ ∀ x : ℝ, 0 < x →
      |r x| ≤ C * ((x-center)^(2*d) + (x-center)^(2*m)) := by
  obtain ⟨k,B,hB,hg⟩ := hr
  obtain ⟨δ,hδ,he⟩ := hs
  let C := 1 + B + B / δ^(2*d)
  have h0 : 0 ≤ B / δ^(2*d) := by positivity
  have h1 : 1 ≤ C := by unfold C; linarith
  have h2 : B ≤ C := by unfold C; linarith
  have h3 : B / δ^(2*d) ≤ C := by unfold C; linarith
  have hc := zero_le_one.trans h1
  refine ⟨d+k,C,by omega,hc,fun x hx => ?_⟩
  rw [← (even_two_mul d).pow_abs, ← (even_two_mul (d+k)).pow_abs]
  by_cases h : |x-center| < δ
  · apply (he x h).trans
    exact (le_add_of_nonneg_right (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) h1)
  apply (hg x hx).trans
  rcases le_total |x-center| 1 with h' | h'
  · rw [max_eq_left h', one_pow, mul_one]
    have hm : B ≤ C * δ^(2*d) := (div_le_iff₀ (by positivity)).mp h3
    exact hm.trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hδ.le
      (le_of_not_gt h) _).trans (le_add_of_nonneg_right (by positivity))) hc)
  · rw [max_eq_right h']
    exact mul_le_mul h2 ((pow_le_pow_right₀ h' (by omega : k ≤ 2*(d+k))).trans
      (le_add_of_nonneg_left (by positivity))) (by positivity) hc

/-- Global bound for the Taylor remainder, suitable for arbitrary moments. -/
theorem taylor_global {f : ℝ → ℝ} (hf : ContDiffOn ℝ ⊤ f (Set.Ioi 0)) (hg : Growth f)
    (d : ℕ) :
    ∃ (m : ℕ) (C : ℝ), d ≤ m ∧ 0 ≤ C ∧ ∀ x : ℝ, 0 < x →
      |f x - taylor f (2*d) x| ≤ C * ((x-center)^(2*d) + (x-center)^(2*m)) :=
  global_even_bound (hg.sub (taylor_growth f (2*d))) d (taylor_local hf (2*d))

end OddZeta.Asym

/-! ## Averaging the polynomial and its remainder (§4) -/

namespace OddZeta.Asym

open Finset MeasureTheory Filter Asymptotics

variable {w : ℕ → ℝ → ℝ}

/-- Transfer of a pointwise estimate to the same asymptotic order. -/
theorem Err.dom {a b : ℕ → ℝ} {d : ℕ} (hb : Err d b)
    (h : ∀ n : ℕ, 0 < n → |a n| ≤ b n) : Err d a := by
  apply IsBigO.trans _ hb
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [Real.norm_eq_abs]
  exact h n hn

namespace Moments

/-- The underlying density is integrable. -/
theorem density_integrable (M : Moments w) {n : ℕ} (hn : 0 < n) :
    IntegrableOn (w n) (Set.Ioi 0) := by
  simpa using M.integrable n hn 0

/-- A bound by two moments controls absolute integrability and the integral. -/
theorem dominate (M : Moments w) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioi 0)) {d e : ℕ} {C : ℝ}
    (hb : ∀ x : ℝ, 0 < x → |f x| ≤ C * ((x-center)^d + (x-center)^e))
    {n : ℕ} (hn : 0 < n) :
    IntegrableOn (fun t => w n t * f t) (Set.Ioi 0) ∧
      |expect w n f| ≤ C * (moment w n d + moment w n e) := by
  let p := fun i (t : ℝ) => w n t * (t-center)^(i:ℕ)
  let b := fun t => C * (p d t + p e t)
  have hi : IntegrableOn b (Set.Ioi 0) :=
    Integrable.const_mul ((M.integrable n hn d).add (M.integrable n hn e)) C
  have hle : (fun t => ‖w n t * f t‖) ≤ᵐ[volume.restrict (Set.Ioi 0)] b := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp := M.nonneg n hn t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    refine (mul_le_mul_of_nonneg_left (hb t ht) hp).trans ?_
    unfold b p
    exact le_of_eq (by ring)
  have hi' : IntegrableOn (fun t => w n t * f t) (Set.Ioi 0) :=
    Integrable.mono' hi ((M.density_integrable hn).aestronglyMeasurable.mul
      (hf.aestronglyMeasurable measurableSet_Ioi)) hle
  refine ⟨hi', ?_⟩
  rw [← Real.norm_eq_abs, expect]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae
    (Integrable.norm hi') hi hle).trans ?_)
  unfold b
  rw [integral_const_mul, integral_add (M.integrable n hn d) (M.integrable n hn e)]
  exact le_rfl

/-- The integral exists for any smooth test function of polynomial growth. -/
theorem test_integrable (M : Moments w) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ⊤ f (Set.Ioi 0)) (hg : Growth f) {n : ℕ} (hn : 0 < n) :
    IntegrableOn (fun t => w n t * f t) (Set.Ioi 0) := by
  obtain ⟨d,C,hC,hg⟩ := hg
  suffices he : ∀ x : ℝ, 0 < x → |f x| ≤ C * ((x-center)^0 + (x-center)^(2*d)) from
    (M.dominate hf.continuousOn he hn).1
  intro x hx
  apply (hg x hx).trans
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [pow_zero, ← (even_two_mul d).pow_abs]
  rcases le_total |x-center| 1 with h | h
  · rw [max_eq_left h, one_pow]
    exact le_add_of_nonneg_right (by positivity)
  · rw [max_eq_right h]
    exact (pow_le_pow_right₀ h (by omega : d ≤ 2*d)).trans
      (le_add_of_nonneg_left zero_le_one)

/-- The Taylor polynomial times the density is integrable. -/
theorem taylor_integrable (M : Moments w) (f : ℝ → ℝ) (d : ℕ) {n : ℕ} (hn : 0 < n) :
    IntegrableOn (fun t => w n t * taylor f d t) (Set.Ioi 0) := by
  simp only [taylor, mul_sum, mul_left_comm (w n _) (coeff f _)]
  exact integrable_finsetSum _ fun i _ => Integrable.const_mul (M.integrable n hn i) _

/-- The expectation of a Taylor polynomial is the same linear combination of moments. -/
theorem taylor_expect (M : Moments w) (f : ℝ → ℝ) (d : ℕ) {n : ℕ} (hn : 0 < n) :
    expect w n (taylor f d) = ∑ i ∈ range (d+1), coeff f i * moment w n i := by
  simp only [expect, taylor, mul_sum, mul_left_comm (w n _) (coeff f _)]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro i _
    rw [integral_const_mul, moment, expect]
  · intro i _
    exact Integrable.const_mul (M.integrable n hn i) _

/-- Averaging the Taylor expansion of even order 2d incurs O(n^(-d)). -/
theorem averaged (M : Moments w) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ⊤ f (Set.Ioi 0))
    (hg : Growth f) (d : ℕ) :
    Err d (fun n => expect w n f - ∑ i ∈ range (2*d+1), coeff f i * moment w n i) := by
  obtain ⟨m,C,hm,_,h⟩ := taylor_global hf hg d
  have ha := (M.cost (2*d)).weaken (by omega : d ≤ (2*d+1)/2)
  have hb := (M.cost (2*m)).weaken (by omega : d ≤ (2*m+1)/2)
  apply ((ha.plus hb).scale C).dom
  intro n hn
  have htest := M.test_integrable hf hg hn
  have he := M.dominate (hf.continuousOn.sub (taylor_continuous f (2*d)).continuousOn) h hn
  rw [← M.taylor_expect f (2*d) hn, expect, expect, ← integral_sub htest
    (M.taylor_integrable f (2*d) hn)]
  simpa only [expect, Pi.sub_apply, mul_sub] using he.2

end Moments

end OddZeta.Asym

/-! ## The complete two-correction formula (§4) -/

namespace OddZeta.Asym

open Finset

/-- Derivative of g of the indicated order at the limiting center. -/
noncomputable def jet (k i : ℕ) : ℝ := iteratedDeriv i (g k) center

/-- Coefficient of n for the order k+3. -/
noncomputable def kappa (k : ℕ) : ℝ := 3 * g k center / (2 * (k+2).factorial)

/-- Constant term for the order k+3. -/
noncomputable def lambda (k : ℕ) : ℝ :=
  (7 * jet k 1 + 3 * jet k 2) / (2 * (k+2).factorial)

/-- Coefficient of the reciprocal term for the order k+3. -/
noncomputable def rho (k : ℕ) : ℝ :=
  (3 * jet k 1 + 45 * jet k 2 + 34 * jet k 3 + 6 * jet k 4) / (8 * (k+2).factorial)

namespace Moments
variable {w : ℕ → ℝ → ℝ} {k : ℕ}

/-- Expectation of the weight, including all contributions through order two. -/
theorem average_g (M : Moments w) (hk : 0 < k) :
    Err 3 (fun n => expect w n (g k) - (g k center +
      (3 * jet k 1 + jet k 2) * eps n +
      (jet k 1/4 + 23*jet k 2/4 + 7*jet k 3/2 + jet k 4/2) * eps n ^ 2)) := by
  let a := coeff (g k)
  have ha := M.averaged (g_smooth k) (g_growth hk) 3
  have hb := (((((ha.plus (M.first.error.scale (a 1))).plus (M.second.error.scale (a 2))).plus
    (M.third.error.scale (a 3))).plus (M.fourth.error.scale (a 4))).plus
    ((M.cost 5).scale (a 5))).plus ((M.cost 6).scale (a 6))
  refine hb.eq ?_
  intro n hn
  norm_num [a, coeff, jet, Nat.factorial, sum_range_succ, M.mass n hn]
  ring

/-- Expectation of the derivative, with one fewer term required. -/
theorem average_deriv (M : Moments w) (hk : 0 < k) :
    Err 2 (fun n => expect w n (deriv (g k)) - (jet k 1 +
      (3 * jet k 2 + jet k 3) * eps n)) := by
  let a := coeff (deriv (g k))
  have hs : ContDiffOn ℝ ⊤ (deriv (g k)) (Set.Ioi 0) :=
    (g_smooth k).deriv_of_isOpen isOpen_Ioi le_top
  have ha := M.averaged hs (g_deriv_growth hk) 2
  have hb := (((ha.plus (M.first.leading.scale (a 1))).plus
    (M.second.leading.scale (a 2))).plus ((M.cost 3).scale (a 3))).plus
    ((M.cost 4).scale (a 4))
  refine hb.eq ?_
  intro n hn
  norm_num [a, coeff, jet, Nat.factorial, sum_range_succ, M.mass n hn, iteratedDeriv_succ']
  ring

/-- The normalized errors from the integration-by-parts identity have the
claimed expansion with an O(n^(-2)) remainder. -/
theorem asymptotic (M : Moments w) (hk : 0 < k) (u : ℕ → ℝ)
    (h : ∀ n : ℕ, 0 < n → ((k+2).factorial : ℝ) * u n =
      3/2 * n * expect w n (g k) - expect w n (deriv (g k))) :
    Err 2 (fun n => u n - (kappa k * n + lambda k + rho k / n)) := by
  have hc := (((M.average_g hk).mul_n.scale (3/2)).minus (M.average_deriv hk)).scale
    (((k+2).factorial : ℝ)⁻¹)
  refine hc.eq ?_
  intro n hn
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have he : ((k+2).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hu : u n = (3/2 * n * expect w n (g k) - expect w n (deriv (g k))) /
      ((k+2).factorial : ℝ) := (eq_div_iff he).mpr (by rw [mul_comm, h n hn])
  rw [hu, kappa, lambda, rho, eps]
  field_simp
  ring

end Moments

end OddZeta.Asym

/-! ## Rational polynomials for all three coefficients (§4) -/

namespace OddZeta.Asym

open Finset Real Filter Polynomial
open scoped Topology

/-- Exact exponential value at the expansion point. -/
theorem exp_center : exp (-center) = 1/16 := by
  rw [center, exp_neg, show (4:ℝ) = (↑(4:ℕ) : ℝ) by norm_num, exp_nat_mul, exp_log (by norm_num)]
  norm_num

/-- The rational multiple of the power of log 2. -/
theorem kappa_eq (k : ℕ) :
    kappa k = 8 * center^k / (5 * (k+2).factorial) := by
  rw [kappa, g, exp_center]
  ring

/-- The specific value of the slope at order seven. -/
theorem kappa_seven : kappa 4 = 128/225 * (log 2)^4 := by
  norm_num [kappa_eq, center, Nat.factorial]
  ring

/-- The denominator in the test function. -/
noncomputable def den (x : ℝ) : ℝ := 1-exp (-x)

/-- Every derivative of the denominator at the center. -/
theorem den_iter (n : ℕ) :
    iteratedDeriv n den center =
      (if n = 0 then (1:ℝ) else 0) - (-1)^n * (1/16) := by
  by_cases h : n = 0
  · subst n
    simp [den, exp_center]
  · unfold den
    rw [ite_eq_right h, zero_sub, iteratedDeriv_const_sub (Nat.pos_of_ne_zero h),
      iteratedDeriv_neg, show (fun x : ℝ => exp (-x)) = fun x => exp ((-1)*x)
        by funext x; rw [neg_one_mul], iteratedDeriv_exp_const_mul]
    simp only [neg_one_mul, exp_center]

/-- The product with the reciprocal has zero derivatives in positive order. -/
theorem den_identity (n : ℕ) (hn : 0 < n) :
    (∑ i ∈ range (n+1), (n.choose i : ℝ) *
      ((if i = 0 then (1:ℝ) else 0) - (-1)^i * (1/16)) * jet 0 (n-i)) = 0 := by
  have h : den * g 0 =ᶠ[𝓝 center] fun _ => 1 := by
    filter_upwards [isOpen_Ioi.eventually_mem (show center ∈ Set.Ioi 0 from center_pos)] with x hx
    rw [Pi.mul_apply, den, g, pow_zero, mul_div_cancel₀ _ (denominator_pos hx).ne']
  have hd : ContDiffAt ℝ n den center := by unfold den; fun_prop
  have hg : ContDiffAt ℝ n (g 0) center :=
    (((g_smooth 0).of_le le_top) center center_pos).contDiffAt (isOpen_Ioi.mem_nhds center_pos)
  have e := h.iteratedDeriv_eq n
  rw [iteratedDeriv_mul hd hg, iteratedDeriv_const, ite_eq_right hn.ne'] at e
  simpa only [den_iter, jet] using e

/-- Exact rational entries of the reciprocal jet through order four. -/
def table : ℕ → ℚ
  | 0 => 16/15
  | 1 => -16/225
  | 2 => 272/3375
  | 3 => -1712/16875
  | _ => 37808/253125

/-- Verification of all the entries without numerical differentiation. -/
theorem jet_zero (i : ℕ) (hi : i ≤ 4) : jet 0 i = (table i : ℝ) := by
  have e0 : jet 0 0 = (16:ℝ)/15 := by norm_num [jet, g, exp_center]
  have e1 := den_identity 1 (by decide)
  have e2 := den_identity 2 (by decide)
  have e3 := den_identity 3 (by decide)
  have e4 := den_identity 4 (by decide)
  norm_num [sum_range_succ, Nat.choose] at e1 e2 e3 e4
  interval_cases i <;> norm_num [table] <;> linarith

/-- Rational polynomial of the derivative of order i, at the fixed exponential value. -/
noncomputable def jetPoly (k i : ℕ) : ℚ[X] :=
  ∑ j ∈ range (i+1),
    C ((i.choose j : ℚ) * (k.descFactorial j : ℚ) * table (i-j)) * X^(k-j)

/-- The polynomial represents the actual derivatives at the expansion point. -/
theorem eval_jet (k i : ℕ) (hi : i ≤ 4) : aeval center (jetPoly k i) = jet k i := by
  have h : g k = (fun x : ℝ => x^k) * g 0 := by funext x; simp [g, div_eq_mul_inv]
  have hp : ContDiffAt ℝ i (fun x : ℝ => x^k) center := by fun_prop
  have hg : ContDiffAt ℝ i (g 0) center :=
    (((g_smooth 0).of_le le_top) center center_pos).contDiffAt (isOpen_Ioi.mem_nhds center_pos)
  rw [jetPoly, map_sum, jet, h, iteratedDeriv_mul hp hg]
  refine sum_congr rfl ?_
  intro j _
  have ha (q : ℚ) : algebraMap ℚ ℝ q = (q:ℝ) := rfl
  rw [map_mul, aeval_C, ha, map_pow, aeval_X, iteratedDeriv_pow,
    show iteratedDeriv (i-j) (g 0) center = jet 0 (i-j) from rfl, jet_zero _ (by omega)]
  push_cast
  ring

/-- Polynomial for the coefficient of n. -/
noncomputable def kPoly (k : ℕ) : ℚ[X] :=
  C (8 / (5 * (k+2).factorial : ℚ)) * X^k

/-- Polynomial for the constant term. -/
noncomputable def lPoly (k : ℕ) : ℚ[X] :=
  C (1 / (2 * (k+2).factorial : ℚ)) * (7 * jetPoly k 1 + 3 * jetPoly k 2)

/-- Polynomial for the inverse-linear term. -/
noncomputable def rPoly (k : ℕ) : ℚ[X] :=
  C (1 / (8 * (k+2).factorial : ℚ)) * (3 * jetPoly k 1 + 45 * jetPoly k 2 +
    34 * jetPoly k 3 + 6 * jetPoly k 4)

/-- Evaluation of all three polynomials at the common center. -/
theorem eval_polys (k : ℕ) :
    aeval center (kPoly k) = kappa k ∧ aeval center (lPoly k) = lambda k ∧
    aeval center (rPoly k) = rho k := by
  have ha (q : ℚ) : algebraMap ℚ ℝ q = (q:ℝ) := rfl
  simp only [kPoly, lPoly, rPoly, map_mul, map_add, aeval_C, ha, map_pow, aeval_X, map_ofNat,
    eval_jet k 1 (by decide), eval_jet k 2 (by decide), eval_jet k 3 (by decide),
    eval_jet k 4 (by decide), kappa_eq, lambda, rho]
  push_cast
  exact ⟨by ring, by ring, by ring⟩

/-- The seventh-order expression covered by the independent rational certificate. -/
theorem rho_seven : rho 4 = rhoPolynomial center := by
  rw [← (eval_polys 4).2.2]
  have ha (q : ℚ) : algebraMap ℚ ℝ q = (q:ℝ) := rfl
  norm_num [rPoly, jetPoly, Nat.factorial, Nat.descFactorial, Nat.choose, sum_range_succ,
    table, rhoPolynomial, ha, map_ofNat]
  ring

/-- Certified decimal enclosure for the actual second correction. -/
theorem rho_seven_bounds : 1.172 < rho 4 ∧ rho 4 < 1.173 := by
  rw [rho_seven]
  exact rho_bounds

end OddZeta.Asym

/-! ## A computable rational phase and its uniform error (§4) -/

namespace OddZeta.Asym

open Finset Real Asymptotics Filter Polynomial
open scoped Topology

/-- Rational partial sum of the odd series for 4 log 2. -/
def rationalCenter (n : ℕ) : ℚ :=
  8 * ∑ i ∈ range n, (1/3 : ℚ)^(2*i+1) / (2*(i : ℚ)+1)

/-- Explicit implementation of the rational prediction at order seven. -/
def phase (n : ℕ) : ℚ :=
  let t := rationalCenter n
  let d₁ := 4*t^3*(16/15) + t^4*(-16/225)
  let d₂ := 12*t^2*(16/15) + 8*t^3*(-16/225) + t^4*(272/3375)
  8*t^4/(5*720)*n + (7*d₁ + 3*d₂)/(2*720)

/-- The implementation agrees with the two coefficient polynomials. -/
theorem phase_eq (n : ℕ) : (phase n : ℝ) =
    aeval (rationalCenter n : ℝ) (kPoly 4) * n +
      aeval (rationalCenter n : ℝ) (lPoly 4) := by
  have ha (q : ℚ) : algebraMap ℚ ℝ q = (q:ℝ) := rfl
  norm_num [phase, kPoly, lPoly, jetPoly, table, Nat.descFactorial, Nat.factorial,
    Nat.choose, sum_range_succ, map_ofNat, ha]
  ring

/-- Exponential accuracy of the rational center. -/
theorem rationalCenter_bound (n : ℕ) :
    |(rationalCenter n : ℝ) - center| ≤ 3*(1/9 : ℝ)^n := by
  have e := Real.sum_range_sub_log_div_le (by norm_num : |(1 / 3 : ℝ)| < 1) n
  rw [show (1+1/3 : ℝ)/(1-1/3) = 2 by norm_num, abs_of_pos (by norm_num : 0 < (1/3:ℝ)),
    pow_succ, pow_mul, show (1/3:ℝ)^2 = 1/9 by norm_num] at e
  unfold center rationalCenter
  push_cast
  rw [abs_sub_comm, show 4 * log 2 = 8 * (1/2 * log 2) by ring,
    ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 8)]
  exact (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 8)).trans (le_of_eq (by ring))

/-- The exponential scale is smaller than every fixed inverse power. -/
theorem geometric_error (d : ℕ) : Err d (fun n => (1/9 : ℝ)^n) := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one d
    (by norm_num : (0:ℝ) ≤ 1/9) (by norm_num)
  apply IsBigO.of_bound'
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    eventually_gt_atTop (0:ℕ)] with n he hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (1/9 : ℝ)^n),
    abs_of_nonneg (show 0 ≤ eps n^d by unfold eps; positivity)]
  rw [eps, div_pow 1 (n:ℝ) d, one_pow, le_div_iff₀ (by positivity), mul_comm]
  exact le_of_lt he

/-- The rational phase argument converges faster than any fixed inverse power. -/
theorem rationalCenter_err (d : ℕ) :
    Err d (fun n => (rationalCenter n : ℝ) - center) :=
  ((geometric_error d).scale 3).dom (fun n _ => rationalCenter_bound n)

/-- A first-order decay estimate is sufficient for convergence to zero. -/
theorem Err.limit {a : ℕ → ℝ} (ha : Err 1 a) : Tendsto a atTop (𝓝 0) := by
  apply IsBigO.trans_tendsto ha
  simpa only [eps, pow_one] using
    (tendsto_one_div_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0))

/-- Evaluation of a polynomial preserves the rate near the center. -/
theorem poly_error (d : ℕ) (p : ℚ[X]) :
    Err d (fun n => aeval (rationalCenter n : ℝ) p - aeval center p) := by
  have h : Tendsto (fun n => (rationalCenter n : ℝ)) atTop (𝓝 center) :=
    tendsto_sub_nhds_zero_iff.mp (rationalCenter_err 1).limit
  exact ((p.differentiableAt_aeval (x := center)).isBigO_sub.comp_tendsto h).trans
    (rationalCenter_err d)

/-- The rational prediction agrees with the affine phase to arbitrary power accuracy. -/
theorem phase_error (d : ℕ) :
    Err d (fun n => (phase n : ℝ) - (kappa 4 * n + lambda 4)) := by
  refine (((poly_error (d+1) (kPoly 4)).mul_n).plus (poly_error d (lPoly 4))).eq ?_
  intro n _
  rw [phase_eq, (eval_polys 4).1, (eval_polys 4).2.1]
  ring

/-- The actual exponential scale for a polynomial evaluation. -/
theorem poly_geometric (p : ℚ[X]) :
    (fun n => aeval (rationalCenter n : ℝ) p - aeval center p) =O[atTop]
      (fun n : ℕ => (1/9 : ℝ)^n) := by
  have h : Tendsto (fun n => (rationalCenter n : ℝ)) atTop (𝓝 center) :=
    tendsto_sub_nhds_zero_iff.mp (rationalCenter_err 1).limit
  apply ((p.differentiableAt_aeval (x := center)).isBigO_sub.comp_tendsto h).trans
  apply IsBigO.of_bound 3
  filter_upwards with n
  simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg
    (by positivity : 0 ≤ (1/9 : ℝ)^n)] using rationalCenter_bound n

/-- The claimed O(n 9^(-n)) rate for the discrepancy of the rational phase. -/
theorem phase_geometric :
    (fun n => (phase n : ℝ) - (kappa 4 * n + lambda 4)) =O[atTop]
      (fun n : ℕ => (n:ℝ) * (1/9 : ℝ)^n) := by
  have h1 := (isBigO_refl (fun n : ℕ => (n:ℝ)) atTop).mul (poly_geometric (kPoly 4))
  have h2 : (fun n : ℕ => (1/9 : ℝ)^n) =O[atTop] (fun n : ℕ => (n:ℝ) * (1/9 : ℝ)^n) := by
    apply IsBigO.of_bound'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
    exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hn)
  refine (h1.add ((poly_geometric (lPoly 4)).trans h2)).congr_left ?_
  intro n
  rw [phase_eq, (eval_polys 4).1, (eval_polys 4).2.1]
  ring

end OddZeta.Asym

/-! ## The unconditional sign test at order seven (§4) -/

namespace OddZeta.Asym

open Filter Asymptotics
open scoped Topology

/-- Integer predicted solely from rational arithmetic. -/
def predicted (n : ℕ) : ℤ := ⌊phase n⌋

/-- Passing the grid test involves a rational comparison only. -/
def Pass (n : ℕ) : Prop := Int.fract (phase n) ≤ 1 - 2 / (n:ℚ)

/-- The same test over the reals. -/
theorem pass_iff (n : ℕ) :
    Pass n ↔ Int.fract (phase n : ℝ) ≤ 1 - 2 / (n:ℝ) := by
  have he : ((Int.fract (phase n) : ℚ) : ℝ) ≤ ((1 - 2/(n:ℚ) : ℚ) : ℝ) ↔ Pass n :=
    Rat.cast_le
  push_cast at he
  exact he.symm

/-- The floor of the rational phase is exact after scalar extension. -/
theorem predicted_eq (n : ℕ) :
    (phase n : ℝ) - predicted n = Int.fract (phase n : ℝ) := by
  rw [predicted, ← Rat.cast_fract, Int.fract]
  push_cast
  rfl

/-- The exact asymptotic statement at order seven. -/
def Seventh (u : ℕ → ℝ) : Prop :=
  Err 2 (fun n => u n - (kappa 4 * n + lambda 4 + rho 4 / n))

variable {u : ℕ → ℝ}

/-- The normalized discrepancy from the rational phase converges to rho. -/
theorem Seventh.limit (h : Seventh u) :
    Tendsto (fun n : ℕ => (n:ℝ) * (u n - (phase n : ℝ))) atTop (𝓝 (rho 4)) := by
  have e : Err 1 (fun n => (n:ℝ) * (u n - (phase n : ℝ)) - rho 4) := by
    unfold Seventh at h
    refine ((h.minus (phase_error 2)).mul_n).eq ?_
    intro n hn
    field_simp
    ring
  exact tendsto_sub_nhds_zero_iff.mp e.limit

/-- The sign inequalities hold on every sufficiently large row. -/
theorem Seventh.sign (h : Seventh u) :
    ∀ᶠ n in atTop, Int.fract (phase n : ℝ) + 1/(n:ℝ) < u n - predicted n ∧
      u n - predicted n < Int.fract (phase n : ℝ) + 2/(n:ℝ) := by
  have he := h.limit.eventually (isOpen_Ioo.eventually_mem
    (show rho 4 ∈ Set.Ioo (1:ℝ) 2 from
      ⟨by linarith [rho_seven_bounds.1], by linarith [rho_seven_bounds.2]⟩))
  filter_upwards [he, eventually_gt_atTop (0:ℕ)] with n hn hp
  obtain ⟨h1,h2⟩ := hn
  have hp' : 0 < (n:ℝ) := Nat.cast_pos.mpr hp
  rw [← predicted_eq]
  constructor
  · have h' : 1/(n:ℝ) < u n - phase n := (div_lt_iff₀ hp').mpr (by rwa [mul_comm])
    linarith
  · have h' : u n - phase n < 2/(n:ℝ) := (lt_div_iff₀ hp').mpr (by rwa [mul_comm])
    linarith

/-- Under the original normalization the interval found by the rational
test has one point on either side of the actual target. -/
theorem Seventh.bracket (h : Seventh u) (x : ℝ) (R Q : ℕ → ℝ)
    (hQ : ∀ n : ℕ, 0 < n → 0 < Q n)
    (hu : ∀ n : ℕ, 0 < n → u n = (-1:ℝ)^n * Q n * (x - R n)) :
    ∀ᶠ n in atTop, Pass n →
      0 < (-1:ℝ)^n * (x - (R n + (-1:ℝ)^n * predicted n / Q n)) ∧
      (-1:ℝ)^n * (x - (R n + (-1:ℝ)^n * (predicted n + 1) / Q n)) < 0 := by
  filter_upwards [h.sign, eventually_gt_atTop (0:ℕ)] with n hs hn
  intro hp
  rw [hu n hn] at hs
  exact signed_bracket x (R n) (Q n) (n:ℝ) (predicted n) (Int.fract (phase n : ℝ))
    ((-1:ℝ)^n) (hQ n hn) (Nat.cast_pos.mpr hn)
    (by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num)
    (Int.fract_nonneg _) ((pass_iff n).mp hp) hs.1 hs.2

end OddZeta.Asym

#lint+ docBlameThm
