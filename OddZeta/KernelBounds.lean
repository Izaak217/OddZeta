module

import Batteries.Tactic.Lint
public import OddZeta.Integrals
public import OddZeta.GridPhase
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
public import OddZeta.CoefficientBounds
import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # OddZeta.KernelBounds · v0.2.0 -/

@[expose] public section

/-! ## Inverting the formal Euler derivative (§2)

Applying the formal derivative to (u−X)F produces the transform of
t K'(t). We prove this at each pole and then sum the finite list.
No interchange of a limiting process with differentiation is needed.
-/

namespace OddZeta.Kernel.Inverse
open Real Filter Topology Finset PowerSeries

/-- Formal derivative of any nonnegative integral power of a pole. -/
theorem pole_power (h : ℕ) {u : ℕ} (hu : 0 < u) :
    derivative (pole u ^ h) = h * pole u ^ (h+1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ _ h, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih, pole_deriv hu,
      Nat.cast_succ]
    ring

/-- Partial fractions of the formal Euler derivative of one pole. -/
theorem pole_time (h i : ℕ) {u : ℕ} (hu : 0 < u) :
    derivative (D u * pole (u+i)^(h+1)) =
      C (h:ℚ) * pole (u+i)^(h+1) -
      C (((h:ℚ)+1)*i) * pole (u+i)^(h+1+1) := by
  have e : D u * pole (u+i)^(h+1) =
      pole (u+i)^h - C (i:ℚ) * pole (u+i)^(h+1) := by
    rw [show D u = D (u+i) - i by rw [D_add, add_sub_cancel_right],
      sub_mul, map_natCast, pow_succ', ← mul_assoc, D_pole (by omega), one_mul]
  rw [e, map_sub, Derivation.leibniz, derivative_C, pole_power h (by omega),
    pole_power (h+1) (by omega), map_mul, map_add, map_one, map_natCast, map_natCast,
    Nat.cast_succ, smul_eq_mul, smul_eq_mul]
  ring

/-- Normalized contribution of a single elementary time derivative. -/
noncomputable def atom (h i : ℕ) (t : ℝ) : ℝ :=
  ((h:ℝ) - i*t) * (t^h / h.factorial * exp (-((i:ℝ)*t)))

/-- Inverting the single pole after applying the formal derivative. -/
theorem time_limit {t : ℝ} (ht : 0 ≤ t) (h i : ℕ) :
    Tendsto (fun u : ℕ => (u : ℝ)^(sample t u + 1) *
      ((coeff (sample t u) (derivative (D u * pole (u+i)^(h+1))) : ℚ) : ℝ))
      atTop (𝓝 (atom h i t)) := by
  have he := ((pole_limit ht h i).const_mul (h:ℝ)).sub
    ((pole_limit ht (h+1) i).const_mul (((h:ℝ)+1)*i))
  have e : atom h i t =
      (h:ℝ) * (t^h / h.factorial * exp (-((i:ℝ)*t))) -
      (((h:ℝ)+1)*i) * (t^(h+1) / (h+1).factorial * exp (-((i:ℝ)*t))) := by
    rw [atom, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    have hp := Nat.factorial_pos h
    field_simp
  rw [e]
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  rw [pole_time h i hu, map_sub, coeff_C_mul, coeff_C_mul]
  push_cast
  ring

/-- This atom is exactly t times the derivative of the elementary time kernel,
including the constant monomial when h is zero. -/
theorem atom_deriv (h i : ℕ) (t : ℝ) :
    t * deriv (monoLap h i) t = h.factorial * atom h i t := by
  have he : HasDerivAt (fun x : ℝ => exp (-((i:ℝ)*x)))
      (exp (-((i:ℝ)*t)) * -(i:ℝ)) t := by
    simpa only [mul_one, Pi.neg_apply] using ((hasDerivAt_id' t).const_mul (i:ℝ)).neg.exp
  have hd := ((hasDerivAt_id' t).pow h).fun_mul he
  simp only [Pi.pow_apply, mul_one] at hd
  unfold monoLap
  rw [hd.deriv, atom]
  have hp := Nat.factorial_pos h
  cases h with
  | zero => simp; ring
  | succ h =>
    simp only [Nat.succ_sub_one]
    field_simp
    ring

/-- Finite exponential expansion in the variable t. -/
theorem lapK_sum (r : ℕ) : lapK r =
    fun t => ∑ i ∈ range (r+1), ∑ h ∈ range 4,
      ((A r i h : ℝ)/h.factorial) * monoLap h i t := by
  funext t
  have he := weighted_K 0 r 0 t
  rw [sum_comm] at he
  simpa only [pow_zero, Nat.cast_zero, zero_mul, neg_zero, exp_zero, one_mul, zero_add]
    using he

/-- Differentiating an elementary time kernel is legitimate everywhere. -/
theorem mono_diff (h i : ℕ) (t : ℝ) : DifferentiableAt ℝ (monoLap h i) t := by
  unfold monoLap
  fun_prop

/-- A direct expression for the Euler derivative of the finite sum. -/
theorem time_sum (r : ℕ) (t : ℝ) :
    t * deriv (lapK r) t = ∑ i ∈ range (r+1), ∑ h ∈ range 4,
      (A r i h : ℝ) * atom h i t := by
  have h : HasDerivAt (lapK r)
      (∑ i ∈ range (r+1), ∑ h ∈ range 4,
        ((A r i h : ℝ)/h.factorial) * deriv (monoLap h i) t) t := by
    rw [lapK_sum]
    refine HasDerivAt.fun_sum (fun i _ => ?_)
    refine HasDerivAt.fun_sum (fun h _ => ?_)
    exact (mono_diff h i t).hasDerivAt.const_mul _
  rw [h.deriv, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro h _
  rw [mul_left_comm, atom_deriv, ← mul_assoc,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h))]

/-- The finite inversion formula for tK′. -/
theorem euler_limit {t : ℝ} (ht : 0 ≤ t) (r : ℕ) :
    Tendsto (fun u : ℕ => (u : ℝ)^(sample t u + 1) *
      ((coeff (sample t u) (derivative (D u * F r u)) : ℚ) : ℝ))
      atTop (𝓝 (t * deriv (lapK r) t)) := by
  rw [time_sum]
  have he := tendsto_finsetSum (range (r+1)) fun i _ =>
    tendsto_finsetSum (range 4) fun h _ =>
      (time_limit ht h i).const_mul (A r i h : ℝ)
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with u hu
  rw [F_eq r hu, pf]
  simp only [mul_sum, mul_left_comm (D u) (C _), map_sum, Derivation.leibniz,
    derivative_C, smul_eq_mul, mul_zero, add_zero, coeff_C_mul, Rat.cast_mul, Rat.cast_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro h _
  ring

end OddZeta.Kernel.Inverse

/-! ## Pointwise bounds for the fourfold kernel (§2) -/

namespace OddZeta.Kernel.Inverse
open Real Filter Topology Finset PowerSeries

/-- Contribution of one rate to the scaled logarithmic derivative. -/
noncomputable def component (n u i : ℕ) : ℚ⟦X⟧ :=
  D u * pole (u+i) * F n u

/-- Each rate contributes between zero and the full kernel, coefficientwise. -/
theorem component_bound (n k i : ℕ) {u : ℕ} (hu : 0 < u) :
    0 ≤ coeff k (component n u i) ∧ coeff k (component n u i) ≤ coeff k (F n u) := by
  constructor
  · rw [component, mul_assoc, mul_left_comm]
    exact coeff_nonneg_mul (fun j => (pole_pos (by omega : 0 < u+i) j).le)
      (fun j => (Entropy.removed_pos n j hu).le) k
  · have e : F n u - component n u i = i * (pole (u+i) * F n u) := by
      have h := D_pole (show 0 < u+i by omega)
      rw [D_add, add_mul] at h
      rw [component]
      linear_combination -F n u * h
    rw [← sub_nonneg, ← map_sub, e, coeff_natCast_mul]
    exact mul_nonneg (Nat.cast_nonneg _)
      (coeff_nonneg_mul (fun j => (pole_pos (by omega : 0 < u+i) j).le)
        (fun j => (F_positive _ hu _).le) k)

/-- Separate the i=0 contribution, which gives the full kernel. -/
theorem derivative_formula (n k : ℕ) {u : ℕ} (hu : 0 < u) :
    coeff k (derivative (D u * F n u)) = 3 * coeff k (F n u) +
      4 * ∑ i ∈ range n, coeff k (component n u (i+1)) := by
  have hd : derivative (D u) = -1 := by
    rw [D, map_sub, derivative_C, derivative_X, zero_sub]
  have he : derivative (D u * F n u) =
      C 3 * F n u + C 4 * ∑ i ∈ range n, component n u (i+1) := by
    rw [Derivation.leibniz, F_deriv n hu, hd, smul_eq_mul, smul_eq_mul, sum_range_succ',
      Nat.add_zero, map_ofNat, map_ofNat]
    simp only [component, ← mul_sum, ← sum_mul]
    linear_combination 4 * F n u * D_pole hu
  rw [he, map_add, coeff_C_mul, coeff_C_mul, map_sum]

/-- Coefficientwise inequalities before taking the inversion limit. -/
theorem derivative_bounds (n k : ℕ) {u : ℕ} (hu : 0 < u) :
    3 * coeff k (F n u) ≤ coeff k (derivative (D u * F n u)) ∧
    coeff k (derivative (D u * F n u)) ≤ (4*(n:ℚ)+3) * coeff k (F n u) := by
  rw [derivative_formula n k hu]
  have he := sum_le_sum (s := range n) (fun i _ => (component_bound n k (i+1) hu).2)
  rw [sum_const, card_range, nsmul_eq_mul] at he
  exact ⟨le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (sum_nonneg (fun i _ => (component_bound n k (i+1) hu).1))), by linarith only [he]⟩

/-- The pointwise inequalities, including at zero by continuity. -/
theorem pointwise (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    3 * lapK n t ≤ t * deriv (lapK n) t ∧
      t * deriv (lapK n) t ≤ (4*(n:ℝ)+3) * lapK n t := by
  have hl := lapK_limit ht n
  have hd := euler_limit ht n
  constructor
  · apply le_of_tendsto_of_tendsto (hl.const_mul 3) hd
    filter_upwards [eventually_gt_atTop 0] with u hu
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast (derivative_bounds n (sample t u) hu).1
  · apply le_of_tendsto_of_tendsto hd (hl.const_mul (4*(n:ℝ)+3))
    filter_upwards [eventually_gt_atTop 0] with u hu
    rw [mul_left_comm (4*(n:ℝ)+3)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast (derivative_bounds n (sample t u) hu).2

/-- The centered derivative is strictly positive on the open half-line. -/
theorem lapL_pos (n : ℕ) {t : ℝ} (ht : 0 < t) : 0 < lapL n t := by
  have hk := lapK_pos n ht
  have hd : 0 < t * deriv (lapK n) t :=
    (show 0 < 3 * lapK n t by positivity).trans_le (pointwise n ht.le).1
  rw [lapL_eq, mul_add]
  exact add_pos_of_pos_of_nonneg hd (by positivity)

end OddZeta.Kernel.Inverse

/-! ## Fourfold forward convolution and its transform (§2)

The parameter x is real and strictly positive. We obtain the rational
transform recursively, then evaluate it on the positive integers.
-/

namespace OddZeta.Kernel.Forward
open Real MeasureTheory Set Finset

/-- Exponential tilt of a function on the half-line. -/
noncomputable def weighted (x : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := exp (-x*t) * f t

/-- Absolute convergence and exact value of the Laplace integral. -/
def HasLaplace (f : ℝ → ℝ) (x a : ℝ) : Prop :=
  IntegrableOn (weighted x f) (Ioi 0) ∧ (∫ t in Ioi 0, weighted x f t) = a

/-- Forward convolution. Only values at positive arguments are used. -/
noncomputable def conv (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..t, f s * g (t-s)

/-- Continuity by the parameter-dependent integral theorem. -/
theorem continuous_conv {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (conv f g) := by
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun t s => f s * g (t-s)) (by unfold Function.uncurry; fun_prop) continuous_id

/-- The same tilt may be placed on both factors. -/
theorem weighted_conv (x : ℝ) (f g : ℝ → ℝ) :
    weighted x (conv f g) = conv (weighted x f) (weighted x g) := by
  funext t
  rw [weighted, conv, conv, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  simp only [weighted]
  rw [mul_mul_mul_comm, ← exp_add,
    show -x*s + -x*(t-s) = -x*t by ring]

/-- The value at a convolution is the product of the values. -/
theorem HasLaplace.conv {f g : ℝ → ℝ} {x a b : ℝ}
    (hf : HasLaplace f x a) (hg : HasLaplace g x b) :
    HasLaplace (Forward.conv f g) x (a*b) := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  unfold HasLaplace
  rw [weighted_conv]
  constructor
  · rw [← integrable_indicator_iff measurableSet_Ioi]
    exact integrable_posConvolution hf.1 hg.1 L
  · rw [← hf.2, ← hg.2]
    exact integral_posConvolution hf.1 hg.1 L

/-- One copy of the initial kernel. -/
noncomputable def base (n : ℕ) (t : ℝ) : ℝ := (1-exp (-t))^n

/-- The fourfold convolution on the positive half-line. -/
noncomputable def four (n : ℕ) : ℝ → ℝ :=
  conv (conv (base n) (base n)) (conv (base n) (base n))

/-- The convolution is continuous, including at zero. -/
theorem continuous_four (n : ℕ) : Continuous (four n) := by
  have h : Continuous (base n) := by unfold base; fun_prop
  exact continuous_conv (continuous_conv h h) (continuous_conv h h)

/-- Real factorial product for one factor of the transform. -/
noncomputable def single (n : ℕ) (x : ℝ) : ℝ :=
  n.factorial / ∏ j ∈ range (n+1), (x+j)

/-- Positivity at the exact abscissas needed for cancellation. -/
theorem prod_pos (n : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < ∏ j ∈ range (n+1), (x+j) :=
  Finset.prod_pos fun _ _ => by positivity

/-- Difference recurrence of the factorial ratio. -/
theorem single_step (n : ℕ) {x : ℝ} (hx : 0 < x) :
    single (n+1) x = single n x - single n (x+1) := by
  let P := ∏ j ∈ range (n+1), (x+j)
  have hp : 0 < P := prod_pos n hx
  have e : ∏ j ∈ range (n+1), (x+1+j) = (P * (x+(↑(n+1:ℕ)))) / x := by
    apply (eq_div_iff hx.ne').mpr
    have h := prod_range_succ' (fun j : ℕ => x+j) (n+1)
    rw [prod_range_succ] at h
    simp only [Nat.cast_zero, add_zero, Nat.cast_succ] at h ⊢
    simp_rw [show ∀ j : ℕ, x+1+j = x+((j:ℝ)+1) by intro j; ring]
    exact h.symm
  rw [single, single, single, e, prod_range_succ]
  change ((n+1).factorial : ℝ) / (P * (x+(↑(n+1:ℕ)))) = _
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  change ((n:ℝ)+1)*n.factorial / (P*(x+(n+1:ℝ))) =
    (n.factorial:ℝ) / P - n.factorial / (P*(x+(n+1:ℝ))/x)
  field_simp
  ring

/-- The transform of a single copy, with arbitrary real abscissa. -/
theorem base_laplace (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasLaplace (base n) x (single n x) := by
  induction n generalizing x with
  | zero =>
    have he : weighted x (base 0) = fun t => exp (-x*t) := by
      funext t
      simp [weighted, base]
    rw [HasLaplace, he]
    exact ⟨integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) 0,
      by rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hx)]; simp [single]⟩
  | succ n ih =>
    have hl := ih hx
    have hr := ih (show 0 < x+1 by positivity)
    have he : weighted x (base (n+1)) = fun t => weighted x (base n) t -
        weighted (x+1) (base n) t := by
      funext t
      rw [weighted, weighted, weighted, base, base, pow_succ,
        show -(x+1)*t = -x*t + -t by ring, exp_add]
      ring
    rw [HasLaplace, he]
    exact ⟨hl.1.sub hr.1, by rw [integral_sub hl.1 hr.1, hl.2, hr.2, single_step _ hx]⟩

/-- The fourth power of the transform, on the full positive real axis. -/
theorem four_laplace (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasLaplace (four n) x (single n x ^ 4) := by
  have h := base_laplace n hx
  rw [show single n x ^ 4 = single n x * single n x * (single n x * single n x) by ring]
  exact (h.conv h).conv (h.conv h)

/-- Integer specialization recovers the exact rational normalization. -/
theorem single_nat (n : ℕ) {u : ℕ} (hu : 0 < u) :
    single n u = (Den.factor n u : ℝ) := by
  induction n with
  | zero => simp [single, Den.factor]
  | succ n ih =>
    rw [Den.factor_succ n hu, Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_inv,
      Rat.cast_natCast, ← ih, single, single, prod_range_succ, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add]
    simp only [Nat.cast_add, div_eq_mul_inv, mul_inv]
    ring

/-- Exact transform of the convolution at the integers. -/
theorem four_nat (n : ℕ) {u : ℕ} (hu : 0 < u) :
    HasLaplace (four n) u (massF n u) := by
  have he : massF n u = single n u ^ 4 := by
    rw [massF_formula _ hu, single_nat n hu, Den.factor]
    push_cast
    rfl
  rw [he]
  exact four_laplace n (by positivity)

end OddZeta.Kernel.Forward

/-! ## Uniqueness from integer Laplace data on the positive half-line

Pass to the coordinate y = exp (−t). The integral against each power
of y vanishes. Weierstrass approximation extends this to a continuous
test function concentrated at any specified point.
-/

namespace OddZeta.Kernel.Forward
open Real MeasureTheory Set Filter Topology

/-- The compact coordinate of t. -/
noncomputable def node (t : ℝ) : ℝ := exp (-t)

/-- The compact coordinate takes the open half-line into the unit interval. -/
theorem node_mem {t : ℝ} (ht : 0 < t) : node t ∈ Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le, (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)).le⟩

/-- Zero integral, including absolute integrability. -/
def Cancels (f : ℝ → ℝ) : Prop :=
  IntegrableOn f (Ioi 0) ∧ (∫ t in Ioi 0, f t) = 0

/-- Vanishing of all the integer exponential moments. -/
def Vanishing (h : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, Cancels (fun t => node t ^ n * h t)

variable {h : ℝ → ℝ}

/-- The zeroth moment is the needed absolute-integrability hypothesis. -/
theorem Vanishing.integrable (hv : Vanishing h) : IntegrableOn h (Ioi 0) := by
  simpa only [pow_zero, one_mul] using (hv 0).1

/-- The cancellation property passes to every polynomial. -/
theorem Vanishing.poly (hv : Vanishing h) (P : Polynomial ℝ) :
    Cancels (fun t => P.eval (node t) * h t) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, add_mul]
    exact ⟨hp.1.add hq.1, by rw [integral_add hp.1 hq.1, hp.2, hq.2, add_zero]⟩
  | monomial n a =>
    simp only [Polynomial.eval_monomial, mul_assoc]
    exact ⟨(hv n).1.const_mul a, by rw [integral_const_mul, (hv n).2, mul_zero]⟩

/-- Multiplying by a continuous test of the compact coordinate preserves integrability. -/
theorem Vanishing.test_integrable (hv : Vanishing h) {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn (fun t => f (node t) * h t) (Ioi 0) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn : ContinuousOn f (Icc (0:ℝ) 1))
  have hcont : Continuous (fun t => f (node t)) := by unfold node; fun_prop
  apply hv.integrable.bdd_mul (c := C) hcont.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  exact hC _ (node_mem ht)

/-- Quantitative passage from polynomials to continuous tests. -/
theorem Vanishing.bound (hv : Vanishing h) {f : ℝ → ℝ} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ‖∫ t in Ioi 0, f (node t) * h t‖ ≤ ε * ∫ t in Ioi 0, ‖h t‖ := by
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn ε hε
  have hp := hv.poly P
  have he : (∫ t in Ioi 0, f (node t) * h t) =
      ∫ t in Ioi 0, f (node t) * h t - P.eval (node t) * h t := by
    rw [integral_sub (hv.test_integrable hf) hp.1, hp.2, sub_zero]
  rw [he, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hv.integrable.norm.const_mul ε)
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a := (0:ℝ)))] with t ht
  rw [← sub_mul, norm_mul, Real.norm_eq_abs, abs_sub_comm]
  exact mul_le_mul_of_nonneg_right (hP _ (node_mem ht)).le (norm_nonneg _)

/-- Vanishing against every continuous test function of the compact coordinate. -/
theorem Vanishing.test (hv : Vanishing h) {f : ℝ → ℝ} (hf : Continuous f) :
    Cancels (fun t => f (node t) * h t) := by
  refine ⟨hv.test_integrable hf, norm_le_zero_iff.mp ?_⟩
  have he : Tendsto (fun ε : ℝ => ε * ∫ t in Ioi 0, ‖h t‖) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_mul, id_eq] using (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0) |>
      tendsto_id.mono_left).mul_const (∫ t in Ioi 0, ‖h t‖)
  apply ge_of_tendsto he
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hv.bound hf hε

/-- At a strictly positive point a nonnegative localized test would contradict cancellation. -/
theorem Vanishing.nonpos (hv : Vanishing h) (hc : Continuous h)
    {t : ℝ} (ht : 0 < t) : h t ≤ 0 := by
  by_contra! hp
  have he : ContinuousAt (fun y => h (-log y)) (node t) :=
    hc.continuousAt.comp (continuousAt_log (exp_pos _).ne').neg
  have h₀ : 0 < h (-log (node t)) := by simpa [node] using hp
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp
    (he.eventually (lt_mem_nhds h₀))
  let f : ℝ → ℝ := fun y => max 0 (δ - dist y (node t))
  have hf : Continuous f := by unfold f; fun_prop
  have hs := hv.test hf
  have hpos : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] fun x => f (node x) * h x := by
    apply Eventually.of_forall
    intro x
    change 0 ≤ max 0 (δ-dist (node x) (node t)) * h x
    rcases lt_or_ge (dist (node x) (node t)) δ with hx | hx
    · have hh : 0 < h x := by simpa [node] using hnear hx
      exact mul_nonneg (le_max_left _ _) hh.le
    · rw [max_eq_left (sub_nonpos.mpr hx), zero_mul]
  have ha := (integral_eq_zero_iff_of_nonneg_ae hpos hs.1).mp hs.2
  have hh : Continuous (fun x => f (node x) * h x) := by unfold node; fun_prop
  have hz := Measure.eqOn_open_of_ae_eq ha isOpen_Ioi hh.continuousOn continuousOn_const ht
  change f (node t) * h t = 0 at hz
  have hm : f (node t) = δ := by simp [f,max_eq_right hδ.le]
  rw [hm] at hz
  exact (mul_pos hδ hp).ne' hz

/-- Integer exponential moments determine every continuous integrable function here. -/
theorem Vanishing.zero (hv : Vanishing h) (hc : Continuous h)
    {t : ℝ} (ht : 0 < t) : h t = 0 := by
  have hh : Vanishing (fun x => -h x) := by
    intro n
    simp only [mul_neg]
    exact ⟨(hv n).1.neg, by rw [integral_neg, (hv n).2, neg_zero]⟩
  exact le_antisymm (hv.nonpos hc ht) (neg_nonpos.mp (hh.nonpos hc.neg ht))

end OddZeta.Kernel.Forward

/-! ## The fourfold convolution equals the partial-fraction kernel (§2)

Integer Laplace data determine the continuous kernel on the entire
closed positive half-line. The transform formula then follows for
every positive real abscissa.
-/

namespace OddZeta.Kernel.Forward
open Real MeasureTheory Set

/-- A positive integer translate corresponds to one monomial in the compact coordinate. -/
theorem monomial_difference (f g : ℝ → ℝ) (n : ℕ) :
    (fun t => node t ^ n * (weighted 1 f t - weighted 1 g t)) =
      fun t => weighted (↑(n+1:ℕ)) f t - weighted (↑(n+1:ℕ)) g t := by
  funext t
  simp only [node, weighted, Nat.cast_succ, ← exp_nat_mul, mul_sub, ← mul_assoc, ← exp_add,
    show (n:ℝ)*(-t) + -1*t = -((n:ℝ)+1)*t by ring]

/-- Two continuous functions with the same absolutely convergent Laplace integrals
at all positive integers coincide on the positive half-line. -/
theorem unique {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ u : ℕ, 0 < u → ∃ a : ℝ, HasLaplace f u a ∧ HasLaplace g u a) :
    EqOn f g (Ici 0) := by
  let d := fun t => weighted 1 f t - weighted 1 g t
  have hv : Vanishing d := by
    intro n
    obtain ⟨a, h₁, h₂⟩ := h (n+1) (by omega)
    unfold d
    rw [monomial_difference]
    exact ⟨h₁.1.sub h₂.1, by rw [integral_sub h₁.1 h₂.1, h₁.2, h₂.2, sub_self]⟩
  have hd : Continuous d := by unfold d weighted; fun_prop
  have he : EqOn f g (Ioi 0) := by
    intro t ht
    have ht' := hv.zero hd ht
    unfold d weighted at ht'
    exact mul_left_cancel₀ (exp_pos _).ne' (sub_eq_zero.mp ht')
  rw [← closure_Ioi]
  exact he.closure hf hg

/-- The partial-fraction kernel has the same integer transform data. -/
theorem kernel_nat (n : ℕ) {u : ℕ} (hu : 0 < u) :
    HasLaplace (lapK n) u (massF n u) := by
  unfold HasLaplace weighted
  constructor
  · simpa only [pow_zero, one_mul, neg_mul] using lapK_integrable 0 n hu
  · simpa only [pow_zero, one_mul, neg_mul, Nat.factorial_zero, Nat.cast_one, massF] using
      lapK_moment 0 n hu

/-- The kernel in the power-series construction is exactly the fourfold convolution
of t ↦ (1−exp(−t))ⁿ, including the common endpoint t=0. -/
theorem lapK_four (n : ℕ) : EqOn (lapK n) (four n) (Ici 0) :=
  unique (continuous_iff_continuousAt.mpr (fun t => (lapK_deriv n t).continuousAt))
    (continuous_four n) (fun u hu => ⟨massF n u, kernel_nat n hu, four_nat n hu⟩)

/-- Exact transform of the actual partial-fraction kernel at every positive real x. -/
theorem lapK_real (n : ℕ) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => exp (-(x*t)) * lapK n t) (Ioi 0) ∧
    (∫ t in Ioi 0, exp (-(x*t)) * lapK n t) =
      ((n.factorial:ℝ) / ∏ j ∈ Finset.range (n+1), (x+j))^4 := by
  have he : EqOn (weighted x (four n)) (fun t => exp (-(x*t)) * lapK n t) (Ioi 0) := by
    intro t ht
    rw [weighted, neg_mul, ← lapK_four n (show t ∈ Ici 0 from (mem_Ioi.mp ht).le)]
  have h := four_laplace n hx
  exact ⟨h.1.congr_fun he measurableSet_Ioi,
    (setIntegral_congr_fun measurableSet_Ioi he.symm).trans h.2⟩

end OddZeta.Kernel.Forward

/-! ## The partial fractions at arbitrary positive real arguments (§2) -/

namespace OddZeta.Kernel.Forward
open Finset MeasureTheory Real Set

/-- Each pole monomial has the expected transform at any positive real abscissa. -/
theorem mono_real (h i : ℕ) {x : ℝ} (hx : 0 < x) :
    HasLaplace (monoLap h i) x (h.factorial / (x+i)^(h+1)) := by
  have he : weighted x (monoLap h i) =
      fun t => t^h * exp (-((x+i)*t)) := by
    funext t
    rw [weighted, monoLap, mul_left_comm, ← exp_add]
    ring_nf
  have hh := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (by positivity : (0:ℝ) < h+1) (by positivity : 0 < x+i)
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, ← Nat.cast_succ,
    Real.rpow_natCast] at hh
  simp only [Real.rpow_natCast] at hh
  rw [div_pow, one_pow, one_div, inv_mul_eq_div] at hh
  rw [HasLaplace, he]
  refine ⟨?_,hh⟩
  by_contra ha
  have hz := integral_undef ha
  rw [hh] at hz
  exact (show (0:ℝ) < h.factorial / (x+i)^(h+1) by positivity).ne' hz

/-- Scalar multiple of a pole monomial with the factorial absorbed. -/
theorem mono_scaled (h i : ℕ) (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasLaplace (fun t => a / h.factorial * monoLap h i t) x (a / (x+i)^(h+1)) := by
  have hh := mono_real h i hx
  have he : weighted x (fun t => a / h.factorial * monoLap h i t) =
      fun t => (a / h.factorial) * weighted x (monoLap h i) t := by
    funext t
    rw [weighted, weighted, mul_left_comm]
  rw [HasLaplace, he]
  refine ⟨hh.1.const_mul _,?_⟩
  rw [integral_const_mul, hh.2]
  have hp := Nat.factorial_pos h
  field_simp

/-- Finite summation preserves the transform identity. -/
theorem sum_transform {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ) (a : ι → ℝ) (x : ℝ)
    (h : ∀ i ∈ s, HasLaplace (f i) x (a i)) :
    HasLaplace (fun t => ∑ i ∈ s, f i t) x (∑ i ∈ s, a i) := by
  have he : weighted x (fun t => ∑ i ∈ s, f i t) =
      fun t => ∑ i ∈ s, weighted x (f i) t := by funext t; simp only [weighted,mul_sum]
  rw [HasLaplace, he]
  refine ⟨integrable_finsetSum _ (fun i hi => (h i hi).1),?_⟩
  rw [integral_finsetSum _ (fun i hi => (h i hi).1)]
  exact sum_congr rfl (fun i hi => (h i hi).2)

/-- The complete real partial-fraction identity with the same A as in the
arithmetic denominator argument. The index h denotes pole order h+1. -/
theorem partial_fractions (n : ℕ) {x : ℝ} (hx : 0 < x) :
    (n.factorial:ℝ)^4 / (∏ i ∈ range (n+1), (x+i)^4) =
      ∑ i ∈ range (n+1), ∑ h ∈ range 4, (A n i h:ℝ) / (x+i)^(h+1) := by
  have he := sum_transform (range (n+1))
    (fun i t => ∑ h ∈ range 4, (A n i h:ℝ)/h.factorial * monoLap h i t)
    (fun i => ∑ h ∈ range 4, (A n i h:ℝ) / (x+i)^(h+1)) x
    (fun i _ => sum_transform (range 4) _ _ x (fun h _ => mono_scaled h i _ hx))
  rw [← Inverse.lapK_sum] at he
  rw [Finset.prod_pow, ← div_pow, ← (lapK_real n hx).2, ← he.2]
  simp only [weighted, neg_mul]

end OddZeta.Kernel.Forward

/-! ## Sharp behavior at the initial endpoint (§4) -/

namespace OddZeta.Kernel.Inverse
open Real Filter Topology PowerSeries Asymptotics

/-- Replacing every rate by the smallest rate increases every Taylor coefficient. -/
theorem F_upper (n : ℕ) {u : ℕ} (hu : 0 < u) (k : ℕ) :
    coeff k (F n u) ≤ (n.factorial : ℚ)^4 * coeff k (pole u^(4*n+3+1)) := by
  induction n generalizing k with
  | zero => simp [F_zero]
  | succ n ih =>
    let f := C ((n.factorial : ℚ)^4) * pole u^(4*n+3+1)
    have he (j : ℕ) : coeff j (F n u) ≤ coeff j f := by
      unfold f
      rw [coeff_C_mul]
      exact ih j
    have hp (j : ℕ) : 0 ≤ coeff j f := (F_positive n hu j).le.trans (he j)
    have hm := coeff_le_mul (fun j => (pole_pow_pos (by omega : 0 < u+(n+1)) 3 j).le)
      hp (pole_decreasing 3 hu (by omega : u ≤ u+(n+1))) he k
    have eq : pole u^4 * f = C ((n.factorial : ℚ)^4) * pole u^(4*(n+1)+3+1) := by
      rw [show 4*(n+1)+3+1 = 4+(4*n+3+1) by omega, pow_add, mul_left_comm]
    rw [eq, coeff_C_mul] at hm
    rw [F_succ, mul_assoc, ← map_natCast (C (R := ℚ)) (n+1), ← map_pow,
      coeff_C_mul, Nat.factorial_succ, Nat.cast_mul, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hm (by positivity)

/-- Leading power of the kernel at zero. -/
noncomputable def principal (n : ℕ) (t : ℝ) : ℝ :=
  (n.factorial:ℝ)^4 * (t^(4*n+3) / (4*n+3).factorial)

/-- Global upper bound by the exact leading power. -/
theorem leading_upper (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    lapK n t ≤ principal n t := by
  have h := (pole_limit ht (4*n+3) 0).const_mul ((n.factorial:ℝ)^4)
  simp only [Nat.add_zero, Nat.cast_zero, zero_mul, neg_zero, exp_zero, mul_one] at h
  apply le_of_tendsto_of_tendsto (lapK_limit ht n) h
  filter_upwards [eventually_gt_atTop 0] with u hu
  rw [mul_left_comm ((n.factorial:ℝ)^4)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast F_upper n hu (sample t u)

/-- The coefficient is sharp to relative error tending to zero at the endpoint. -/
theorem leading_equivalent (n : ℕ) :
    lapK n ~[𝓝[>] (0:ℝ)] principal n := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < principal n t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h : 0 < t := ht
    unfold principal
    positivity
  apply (isEquivalent_iff_tendsto_one (hp.mono (fun _ ht => ht.ne'))).mpr
  have he : Tendsto (fun t : ℝ => exp (-((n:ℝ)*t))) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun t : ℝ => exp (-((n:ℝ)*t))) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' he tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin, hp] with t ht h
    rw [Pi.div_apply, le_div_iff₀ h, mul_comm, principal, mul_assoc]
    exact lapK_lower n (show 0 < t from ht).le
  · filter_upwards [self_mem_nhdsWithin, hp] with t ht h
    rw [Pi.div_apply, div_le_one h]
    exact leading_upper n (show 0 < t from ht).le

end OddZeta.Kernel.Inverse

/-! ## The actual integral on the unit simplex (§2) -/

namespace OddZeta.Kernel.Forward
open Real Set

/-- The alternative parenthesization of the fourfold convolution. -/
noncomputable def nested (n : ℕ) : ℝ → ℝ :=
  conv (base n) (conv (base n) (conv (base n) (base n)))

/-- Reassociation follows directly from uniqueness and the transform product. -/
theorem lapK_nested (n : ℕ) : EqOn (lapK n) (nested n) (Ici 0) := by
  have hc : Continuous (base n) := by unfold base; fun_prop
  apply unique (continuous_iff_continuousAt.mpr (fun t => (lapK_deriv n t).continuousAt))
    (continuous_conv hc (continuous_conv hc (continuous_conv hc hc)))
  intro u hu
  have he := base_laplace n (show 0 < (u:ℝ) by positivity)
  refine ⟨single n u ^ 4, ?_, ?_⟩
  · have h := kernel_nat n hu
    rw [single_nat n hu, Den.factor]
    rw [massF_formula _ hu] at h
    push_cast
    exact h
  · rw [show single n u ^ 4 = single n u * (single n u * (single n u * single n u)) by ring]
    exact he.conv (he.conv (he.conv he))

/-- Rescale a convolution whose upper bound has the form t times x. -/
theorem scaled_conv (f g : ℝ → ℝ) (t x : ℝ) :
    conv f g (t*x) = t * ∫ v in (0:ℝ)..x, f (t*v) * g (t*(x-v)) := by
  have he := intervalIntegral.mul_integral_comp_mul_left
    (f := fun v => f v * g (t*x-v)) (a := 0) (b := x) (c := t)
  simpa only [mul_zero, mul_sub, conv] using he.symm

/-- The integral over v₁,v₂,v₃ ≥ 0 and v₁+v₂+v₃ ≤ 1, with the fourth
coordinate determined by the unit-sum constraint. -/
noncomputable def simplex (n : ℕ) (t : ℝ) : ℝ :=
  ∫ a in (0:ℝ)..1, ∫ b in (0:ℝ)..(1-a), ∫ c in (0:ℝ)..(1-a-b),
    base n (t*a) * base n (t*b) * base n (t*c) * base n (t*(1-a-b-c))

/-- The simplex formula, with precisely three powers of t in its Jacobian. -/
theorem lapK_simplex (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    lapK n t = t^3 * simplex n t := by
  have he : lapK n t = nested n (t*1) := by rw [mul_one]; exact lapK_nested n ht
  rw [he, nested, scaled_conv, simplex, show t^3 = t*(t*t) by ring, mul_assoc t]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro a _
  simp only [scaled_conv]
  rw [← mul_assoc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro b _
  dsimp only
  rw [← mul_assoc, ← mul_assoc, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro c _
  dsimp only
  ring

end OddZeta.Kernel.Forward

#lint+ docBlameThm
