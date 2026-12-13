module

import Batteries.Tactic.Lint
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.Asymptotics.Ring
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! # OddZeta.Moments · v0.2.0 -/

@[expose] public section

/-! ## Quantities for the asymptotic expansion (§4)

The index k of g is the zeta order minus three. The index j of cumul
is the cumulant order minus one. The parameter w is a density on the
positive half-line with respect to Lebesgue measure.
-/

namespace OddZeta.Asym
open Finset MeasureTheory

/-- Center of the limiting kernel. -/
noncomputable def center : ℝ := 4 * Real.log 2

/-- Reciprocal powers over the inclusive interval from n to 2n. -/
noncomputable def invSum (n d : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), 1 / ((n+i : ℕ) : ℝ)^d

/-- Cumulant of order j+1 after translation by the center. -/
noncomputable def cumul (n j : ℕ) : ℝ :=
  4 * (j.factorial : ℝ) * invSum n (j+1) - (if j = 0 then center else 0)

/-- Expectation against the density at n. -/
noncomputable def expect (w : ℕ → ℝ → ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), w n t * f t

/-- Moment of the variable translated by the fixed center. -/
noncomputable def moment (w : ℕ → ℝ → ℝ) (n k : ℕ) : ℝ :=
  expect w n (fun t => (t-center)^k)

/-- The test function at order k+3, only evaluated for positive t. -/
noncomputable def g (k : ℕ) (t : ℝ) : ℝ := t^k / (1 - Real.exp (-t))

/-- The data used to pass from the kernel to scalar expansions. -/
structure Moments (w : ℕ → ℝ → ℝ) : Prop where
  /-- Nonnegativity at positive arguments. -/
  nonneg : ∀ n : ℕ, 0 < n → ∀ t : ℝ, 0 < t → 0 ≤ w n t
  /-- Integrability of every centered power. -/
  integrable : ∀ n : ℕ, 0 < n → ∀ k : ℕ,
    IntegrableOn (fun t => w n t * (t-center)^k) (Set.Ioi 0)
  /-- Normalization. -/
  mass : ∀ n : ℕ, 0 < n → moment w n 0 = 1
  /-- Derivative of the exponential generating series of centered moments. -/
  recurrence : ∀ n : ℕ, 0 < n → ∀ k : ℕ, moment w n (k+1) =
    ∑ j ∈ range (k+1), (k.choose j : ℝ) * cumul n j * moment w n (k-j)

end OddZeta.Asym

/-! ## Algebra of inverse-power error terms (§4) -/

namespace OddZeta.Asym

open Asymptotics Filter Finset

/-- Small parameter 1/n. -/
noncomputable def eps (n : ℕ) : ℝ := 1/(n:ℝ)

/-- Uniform power error in n. -/
def Err (d : ℕ) (f : ℕ → ℝ) : Prop :=
  f =O[atTop] (fun n => eps n ^ d)

variable {d e : ℕ} {f h : ℕ → ℝ}

/-- An explicit bound implies the required asymptotic order. -/
theorem Err.bound (c : ℝ) (hc : ∀ n : ℕ, 0 < n → |f n| ≤ c * eps n ^ d) :
    Err d f := by
  apply IsBigO.of_bound c
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ eps n ^ d by unfold eps; positivity)]
    using hc n hn

/-- Power order is preserved under eventual equality. -/
theorem Err.eq (hf : Err d f) (he : ∀ n : ℕ, 0 < n → f n = h n) : Err d h := by
  refine IsBigO.congr' hf ?_ .rfl
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn using he n hn

/-- Trivial power bound. -/
theorem Err.basic (d : ℕ) : Err d (fun n => eps n ^ d) :=
  isBigO_refl _ _

/-- Vanishing sequences are of any order. -/
theorem Err.zero (d : ℕ) : Err d (fun _ => 0) :=
  Err.bound 0 (by simp)

/-- Constants are bounded. -/
theorem Err.const (a : ℝ) : Err 0 (fun _ => a) :=
  Err.bound |a| (by simp)

/-- Decreasing the requested exponent preserves an error estimate. -/
theorem Err.weaken (hf : Err d f) (hd : e ≤ d) : Err e f := by
  apply IsBigO.trans hf
  apply IsBigO.of_bound'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : 0 ≤ eps n := by unfold eps; positivity
  have h1 : eps n ≤ 1 := (div_le_one (by positivity : 0 < (n:ℝ))).mpr (by exact_mod_cast hn)
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hp _)]
  exact pow_le_pow_of_le_one hp h1 hd

/-- Addition of two errors of the same order. -/
theorem Err.plus (hf : Err d f) (hh : Err d h) : Err d (fun n => f n + h n) :=
  IsBigO.add hf hh

/-- Difference of two errors of the same order. -/
theorem Err.minus (hf : Err d f) (hh : Err d h) : Err d (fun n => f n - h n) :=
  IsBigO.sub hf hh

/-- Scalar multiplication of an error. -/
theorem Err.scale (hf : Err d f) (a : ℝ) : Err d (fun n => a * f n) :=
  IsBigO.const_mul_left hf a

/-- Multiplication adds the exponents. -/
theorem Err.times (hf : Err d f) (hh : Err e h) : Err (d+e) (fun n => f n * h n) :=
  (IsBigO.mul hf hh).congr_right (fun _ => (pow_add _ _ _).symm)

/-- Multiplying by n lowers a positive exponent by one. -/
theorem Err.mul_n (hf : Err (d+1) f) : Err d (fun n => (n:ℝ) * f n) := by
  refine ((isBigO_refl (fun n : ℕ => (n:ℝ)) atTop).mul hf).congr' .rfl ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [pow_succ, eps]
  field_simp

/-- Finite sums keep the same order. -/
theorem Err.sum {ι : Type} (s : Finset ι) (a : ι → ℕ → ℝ)
    (hs : ∀ i ∈ s, Err d (a i)) : Err d (fun n => ∑ i ∈ s, a i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Err.zero d
  | @insert i s hi ih =>
    have h1 := hs i (mem_insert_self _ _)
    have h2 := ih (fun j hj => hs j (mem_insert_of_mem hj))
    simpa only [sum_insert hi] using h1.plus h2

/-- A two-term expansion without a constant term. -/
def Expansion (f : ℕ → ℝ) (a b : ℝ) : Prop :=
  Err 3 (fun n => f n - (a * eps n + b * eps n ^ 2))

variable {a b c r : ℝ}

/-- The remainder attached to an expansion. -/
theorem Expansion.error (hf : Expansion f a b) :
    Err 3 (fun n => f n - (a * eps n + b * eps n ^ 2)) := hf

/-- An expansion always starts at order one or higher. -/
theorem Expansion.first (hf : Expansion f a b) : Err 1 f := by
  refine (((hf.error.weaken (by decide : 1 ≤ 3)).plus ((Err.basic 1).scale a)).plus
    (((Err.basic 2).weaken (by decide : 1 ≤ 2)).scale b)).eq ?_
  intro n _
  ring

/-- Retaining only the leading term gives an error of order two. -/
theorem Expansion.leading (hf : Expansion f a b) :
    Err 2 (fun n => f n - a * eps n) := by
  refine ((hf.error.weaken (by decide : 2 ≤ 3)).plus ((Err.basic 2).scale b)).eq ?_
  intro n _
  ring

/-- Product expansion at total degree two. -/
theorem Expansion.times (hf : Expansion f a b) (hh : Expansion h c r) :
    Expansion (fun n => f n * h n) 0 (a*c) := by
  refine ((hf.leading.times hh.first).plus (((Err.basic 1).scale a).times hh.leading)).eq ?_
  intro n _
  ring

/-- Addition of expansions. -/
theorem Expansion.plus (hf : Expansion f a b) (hh : Expansion h c r) :
    Expansion (fun n => f n + h n) (a+c) (b+r) := by
  refine (hf.error.plus hh.error).eq ?_
  intro n _
  ring

/-- Multiplication by a scalar. -/
theorem Expansion.scale (hf : Expansion f a b) (c : ℝ) :
    Expansion (fun n => c * f n) (c*a) (c*b) := by
  refine (hf.error.scale c).eq ?_
  intro n _
  ring

/-- Transfer to an eventually equal sequence and equal coefficients. -/
theorem Expansion.eq (hf : Expansion f a b) (he : ∀ n : ℕ, 0 < n → f n = h n)
    (ha : a = c) (hb : b = r) : Expansion h c r := by
  subst c r
  exact hf.error.eq (by intro n hn; rw [he n hn])

end OddZeta.Asym

/-! ## Two terms of the reciprocal-power sums with uniform errors (§4) -/

namespace OddZeta.Asym

open Finset Real

/-- Remainder in the logarithmic increment, in reciprocal coordinates. -/
noncomputable def logErr (y : ℝ) : ℝ :=
  log (1+y) + y/2 + y^2/12 - (y/(1+y)/2 + (y/(1+y))^2/12) - y

/-- The first three corrections cancel and the derivative is elementary. -/
theorem logErr_deriv {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt logErr (y^4 / (6*(1+y)^3)) y := by
  have h : 1+y ≠ 0 := by positivity
  have a := hasDerivAt_id' y
  have b := a.const_add 1
  have c := a.div b h
  convert ((((b.log h).add (a.div_const 2)).add ((a.pow 2).div_const 12)).sub
    ((c.div_const 2).add ((c.pow 2).div_const 12))).sub a using 1
  · rfl
  · simp only [Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, one_mul]
    field_simp
    ring

/-- An error small enough to be summed over a dyadic interval. -/
theorem logErr_bound {x : ℝ} (hx : 0 < x) (h1 : x ≤ 1) :
    |logErr x| ≤ 3*x^4 := by
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope logErr
    (fun y => y^4 / (6*(1+y)^3)) hx
    (fun y hy => (logErr_deriv hy.1).continuousAt.continuousWithinAt)
    (fun y hy => logErr_deriv hy.1.le)
  have h0 : logErr 0 = 0 := by simp [logErr]
  rw [h0, sub_zero, sub_zero, eq_div_iff hx.ne'] at e
  have h : 0 < c := hc.1
  have h2 : 1 ≤ 6*(1+c)^3 := by
    have hz : 1 ≤ (1+c)^3 := one_le_pow₀ (by linarith)
    linarith
  rw [← e, abs_of_nonneg (by positivity)]
  calc
    _ ≤ x^4 * 1 := by
      gcongr
      · exact (div_le_self (by positivity) h2).trans (pow_le_pow_left₀ h.le hc.2.le _)
    _ ≤ _ := by linarith [show 0 ≤ x^4 by positivity]

/-- Three elementary primitives for powers one, two and three. -/
noncomputable def primitive (d : ℕ) (x : ℝ) : ℝ :=
  match d with
  | 1 => log x - 1/x/2 - (1/x)^2/12
  | 2 => -(1/x) - (1/x)^2/2
  | _ => -(1/x)^2/2

/-- Unit increment estimate for degree one. -/
theorem step_one {x : ℝ} (hx : 1 ≤ x) :
    |primitive 1 (x+1) - primitive 1 x - 1/x^1| ≤ 3*(1/x)^4 := by
  have hp : 0 < x := by linarith
  have he := logErr_bound (by positivity : 0 < 1/x) (one_div_le_one_div_of_le (by norm_num) hx
    |>.trans (by norm_num))
  have e : primitive 1 (x+1) - primitive 1 x - 1/x^1 = logErr (1/x) := by
    rw [primitive, primitive, logErr, show 1+1/x = (x+1)/x by field_simp,
      log_div (by positivity) hp.ne']
    field_simp
    ring
  rwa [e]

/-- Unit increment estimate for degree two. -/
theorem step_two {x : ℝ} (hx : 1 ≤ x) :
    |primitive 2 (x+1) - primitive 2 x - 1/x^2| ≤ 3*(1/x)^4 := by
  have hp : 0 < x := by linarith
  have he : primitive 2 (x+1) - primitive 2 x - 1/x^2 =
      -((1/x)^4 * (x/(x+1))^2 / 2) := by
    rw [primitive, primitive]
    field_simp
    ring
  have h : x/(x+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  rw [he, abs_neg, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (1/x)^4 * (1 : ℝ)^2 / 2 := by gcongr
    _ ≤ _ := by linarith [show 0 ≤ (1/x)^4 by positivity]

/-- Unit increment estimate for degree three. -/
theorem step_three {x : ℝ} (hx : 1 ≤ x) :
    |primitive 3 (x+1) - primitive 3 x - 1/x^3| ≤ 3*(1/x)^4 := by
  have hp : 0 < x := by linarith
  have he : primitive 3 (x+1) - primitive 3 x - 1/x^3 =
      -((1/x)^4 * ((3*x^2+2*x)/(2*(x+1)^2))) := by
    change -(1/(x+1))^2/2 - (-(1/x)^2/2) - 1/x^3 = _
    field_simp
    ring
  rw [he, abs_neg, abs_of_nonneg (by positivity), mul_comm 3 ((1/x)^4)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg x]

/-- Sum the increment bounds, keeping both endpoint terms. -/
theorem sum_bound (d : ℕ) (h : ∀ x : ℝ, 1 ≤ x →
    |primitive d (x+1) - primitive d x - 1/x^d| ≤ 3*(1/x)^4)
    {n : ℕ} (hn : 0 < n) :
    |invSum n d - (primitive d (2*n) - primitive d n + 1/(2*(n:ℝ))^d)| ≤
      3*(1/(n : ℝ))^3 := by
  let f := fun i : ℕ => primitive d ((n+i : ℕ) : ℝ)
  let a := fun i : ℕ => 1 / ((n+i : ℕ) : ℝ)^d
  have hi (i : ℕ) : (n : ℝ) ≤ ((n+i : ℕ) : ℝ) := by simp
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have he (i : ℕ) : |f (i+1) - f i - a i| ≤ 3*(1/(n : ℝ))^4 := by
    unfold f a
    rw [← Nat.add_assoc, Nat.cast_succ]
    exact (h _ (hn'.trans (hi i))).trans (by gcongr; omega)
  have hs : |∑ i ∈ range n, (f (i+1) - f i - a i)| ≤ 3*(1/(n : ℝ))^3 := by
    calc
      _ ≤ ∑ i ∈ range n, |f (i+1) - f i - a i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range n, 3*(1/(n : ℝ))^4 := sum_le_sum (fun i _ => he i)
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; field_simp
  rw [sum_sub_distrib, sum_range_sub] at hs
  rw [invSum, sum_range_succ]
  have e2 : ((n+n : ℕ) : ℝ) = 2*(n:ℝ) := by push_cast; ring
  rw [e2, add_sub_add_right_eq_sub, abs_sub_comm]
  simpa only [f,a, Nat.add_zero, e2] using hs

end OddZeta.Asym

/-! ## Cumulants with two explicit corrections (§4) -/

namespace OddZeta.Asym

open Finset Real

/-- The unit-increment bound in asymptotic notation. -/
theorem reciprocal_error (d : ℕ) (h : ∀ x : ℝ, 1 ≤ x →
    |primitive d (x+1) - primitive d x - 1/x^d| ≤ 3*(1/x)^4) :
    Err 3 (fun n => invSum n d -
      (primitive d (2*n) - primitive d n + 1/(2*(n:ℝ))^d)) :=
  Err.bound 3 (fun _ hn => sum_bound d h hn)

/-- The centering constant cancels in the first cumulant. -/
theorem mean_expansion : Expansion (fun n => cumul n 0) 3 (1/4) := by
  refine ((reciprocal_error 1 (fun _ => step_one)).scale 4).eq ?_
  intro n hn
  have hp : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [cumul, Nat.factorial_zero, Nat.cast_one, ite_true, center, eps,
    primitive, log_mul (by norm_num : (2:ℝ) ≠ 0) hp]
  ring

/-- The variance includes both endpoints of the rate interval. -/
theorem variance_expansion : Expansion (fun n => cumul n 1) 2 (5/2) := by
  refine ((reciprocal_error 2 (fun _ => step_two)).scale 4).eq ?_
  intro n _
  norm_num [cumul, eps, primitive]
  ring

/-- The third cumulant starts at order two. -/
theorem third_expansion : Expansion (fun n => cumul n 2) 0 3 := by
  refine (((reciprocal_error 3 (fun _ => step_three)).scale 8).plus
    (Err.basic 3)).eq ?_
  intro n _
  norm_num [cumul, eps, primitive, Nat.factorial]
  ring

/-- Uniform comparison with the least rate. -/
theorem invSum_bound (j : ℕ) : Err j (fun n => invSum n (j+1)) := by
  apply Err.bound 2
  intro n hn
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [abs_of_nonneg (by unfold invSum; positivity)]
  calc
    _ ≤ ∑ _i ∈ range (n+1), 1/(n:ℝ)^(j+1) := by
      apply sum_le_sum
      intro i _
      gcongr
      omega
    _ = ((n:ℝ)+1)*(1/(n:ℝ)^(j+1)) := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_succ]
    _ ≤ (2*n)*(1/(n:ℝ)^(j+1)) := by gcongr; linarith
    _ = _ := by rw [pow_succ, eps, div_pow, one_pow]; field_simp

/-- For orders at least two, a cumulant of order j+1 costs j inverse powers. -/
theorem cumul_bound (j : ℕ) (hj : j ≠ 0) : Err j (fun n => cumul n j) := by
  simpa only [cumul, ite_eq_right hj, sub_zero] using (invSum_bound j).scale (4*j.factorial)

/-- A common estimate for all cumulant orders. -/
theorem cumul_cost (j : ℕ) : Err ((j+2)/2) (fun n => cumul n j) := by
  by_cases h : j = 0
  · subst j
    exact mean_expansion.first
  exact (cumul_bound j h).weaken (by omega)

end OddZeta.Asym

/-! ## From cumulants to centered moments (§4) -/

namespace OddZeta.Asym

open Finset

variable {w : ℕ → ℝ → ℝ}

namespace Moments

/-- At each fixed order the loss is at least the ceiling of half the order. -/
theorem cost (M : Moments w) (a : ℕ) : Err ((a+1)/2) (fun n => moment w n a) := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    cases a with
    | zero =>
      exact (Err.const 1).eq fun n hn => (M.mass n hn).symm
    | succ k =>
      let b := fun j n => (k.choose j : ℝ) * cumul n j * moment w n (k-j)
      have hb (j : ℕ) (hj : j ∈ range (k+1)) : Err ((k+1+1)/2) (b j) := by
        have hj' := mem_range.mp hj
        have hk := ih (k-j) (by omega)
        exact ((((cumul_cost j).scale (k.choose j)).times hk).weaken (by omega))
      exact (Err.sum (range (k+1)) b hb).eq (fun n hn => (M.recurrence n hn k).symm)

/-- Mean of the shifted variable. -/
theorem first (M : Moments w) : Expansion (fun n => moment w n 1) 3 (1/4) := by
  refine mean_expansion.eq ?_ rfl rfl
  intro n hn
  simpa [M.mass n hn] using (M.recurrence n hn 0).symm

/-- Second moment including the square of the shift. -/
theorem second (M : Moments w) : Expansion (fun n => moment w n 2) 2 (23/2) := by
  refine ((mean_expansion.times M.first).plus variance_expansion).eq ?_ (by norm_num)
    (by norm_num)
  intro n hn
  simpa [M.mass n hn, sum_range_succ] using (M.recurrence n hn 1).symm

/-- Third moment including the cross terms with the moving mean. -/
theorem third (M : Moments w) : Expansion (fun n => moment w n 3) 0 21 := by
  refine (((mean_expansion.times M.second).plus ((variance_expansion.scale 2).times
    M.first)).plus third_expansion).eq ?_ (by norm_num) (by norm_num)
  intro n hn
  simpa [M.mass n hn, sum_range_succ] using (M.recurrence n hn 2).symm

/-- Fourth moment through order two. -/
theorem fourth (M : Moments w) : Expansion (fun n => moment w n 4) 0 12 := by
  have hc : Expansion (fun n => cumul n 3) 0 0 := by
    simpa [Expansion] using cumul_bound 3 (by decide)
  refine ((((mean_expansion.times M.third).plus ((variance_expansion.scale 3).times
    M.second)).plus ((third_expansion.scale 3).times M.first)).plus hc).eq ?_
      (by norm_num) (by norm_num)
  intro n hn
  simpa [M.mass n hn, sum_range_succ, show (3:ℕ).choose 2 = 3 by decide] using
    (M.recurrence n hn 3).symm

end Moments

end OddZeta.Asym

#lint+ docBlameThm
