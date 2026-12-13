module

import Batteries.Tactic.Lint
public import OddZeta.Fractions
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # OddZeta.Integrals · v0.2.0 -/

@[expose] public section

/-! ## Laplace moments and the exact zeta tail (§2) -/

namespace OddZeta.Kernel
open Real Set MeasureTheory Filter

/-- Elementary summand with integral given by the factorial moment. -/
noncomputable def monoLap (d u : ℕ) (t : ℝ) : ℝ :=
  t^d * exp (-((u : ℝ) * t))

/-- A monomial with exponential decay, including the constant monomial. -/
theorem mono_integral (d : ℕ) {u : ℕ} (hu : 0 < u) :
    (∫ t in Ioi (0 : ℝ), monoLap d u t) = d.factorial / (u : ℝ)^(d+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (by positivity : 0 < (d : ℝ)+1) (Nat.cast_pos.mpr hu)
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, ← Nat.cast_succ,
    Real.rpow_natCast] at h
  simp only [Real.rpow_natCast] at h
  unfold monoLap
  rw [h, div_pow, one_pow, one_div, inv_mul_eq_div]

/-- Integrability follows from the nonzero exact integral. -/
theorem mono_integrable (d : ℕ) {u : ℕ} (hu : 0 < u) :
    IntegrableOn (monoLap d u) (Ioi 0) := by
  by_contra h
  have he := integral_undef h
  rw [mono_integral d hu] at he
  exact (div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr hu.ne'))) he

/-- Geometric summation on the open half-line. -/
theorem lap_series (d u : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑' j, monoLap d (u+j) t = monoLap d u t / (1-exp (-t)) := by
  have hg := hasSum_geometric_of_lt_one (exp_pos (-t)).le
    (show exp (-t) < 1 from exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  rw [div_eq_mul_inv, ← (hg.mul_left (monoLap d u t)).tsum_eq]
  apply tsum_congr
  intro j
  rw [monoLap, monoLap, mul_assoc, ← exp_nat_mul, ← exp_add, Nat.cast_add]
  ring_nf

/-- Integral of the geometric tail. The lower order d = 1 is allowed. -/
theorem tail_integral {d u : ℕ} (hd : 0 < d) (hu : 0 < u) :
    (∫ t in Ioi (0 : ℝ), monoLap d u t / (1-exp (-t))) =
      d.factorial * (zetaReal (d+1) - H (d+1) (u-1)) := by
  let f : ℕ → ℝ → ℝ := fun j => monoLap d (u+j)
  have hi (j : ℕ) : IntegrableOn (f j) (Ioi (0 : ℝ)) := mono_integrable d (by omega)
  have hs : HasSum (fun j => ∫ t in Ioi (0 : ℝ), f j t)
      (d.factorial * (zetaReal (d+1) - H (d+1) (u-1))) := by
    convert (zeta_tail (s := d+1) (by omega) hu).mul_left (d.factorial : ℝ) using 1
    funext j
    rw [show f j = monoLap d (u+j) from rfl, mono_integral _ (by omega), mul_one_div]
  have hn : Summable (fun j => ∫ t in Ioi (0 : ℝ), ‖f j t‖) := by
    convert hs.summable using 1
    funext j
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := ht
    exact Real.norm_of_nonneg (show 0 ≤ f j t by unfold f monoLap; positivity)
  rw [← hs.tsum_eq, integral_tsum_of_summable_integral_norm hi hn]
  exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => (lap_series d u ht).symm)

/-- The geometric tail is integrable for all the orders in the paper. -/
theorem tail_integrable {d u : ℕ} (hd : 0 < d) (hu : 0 < u) :
    IntegrableOn (fun t => monoLap d u t / (1-exp (-t))) (Ioi 0) := by
  by_contra h
  have he := integral_undef h
  rw [tail_integral hd hu] at he
  have hp : 0 < zetaReal (d+1) - H (d+1) (u-1) := by
    rw [← (zeta_tail (by omega : 1 < d+1) hu).tsum_eq]
    apply Summable.tsum_pos ((zeta_tail (by omega : 1 < d+1) hu).summable)
      (fun j => by positivity) 0
    positivity
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)) hp.ne') he

end OddZeta.Kernel

/-! ## From the integral on (0,1) to the long-division error (§2) -/

namespace OddZeta.Kernel
open Real MeasureTheory Polynomial Finset Set

/-- The defining integral, with d equal to s-1. -/
noncomputable def integralI (d : ℕ) (p : ℚ[X]) : ℝ :=
  (∫ x in Set.Ioo (0 : ℝ) 1, aeval x p * (-log x)^d / (1-x)) / d.factorial

/-- Exact substitution, valid for any real integrand. -/
theorem log_substitution (g : ℝ → ℝ) :
    (∫ x in Set.Ioo (0 : ℝ) 1, g x) =
      ∫ t in Ioi (0 : ℝ), exp (-t) * g (exp (-t)) := by
  let f := fun t : ℝ => exp (-t)
  let f' := fun t : ℝ => -exp (-t)
  have he : f '' Ioi 0 = Set.Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨exp_pos _, exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨-log x, neg_pos.mpr (log_neg hx hx'), by rw [show f (-log x) = exp (- -log x)
        from rfl, neg_neg, exp_log hx]⟩
  have hd : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt f (f' t) (Ioi 0) t := by
    intro t _
    apply HasDerivAt.hasDerivWithinAt
    simpa [f, f'] using (hasDerivAt_id' t).neg.exp
  have hi : InjOn f (Ioi 0) := fun _ _ _ _ h => neg_injective (exp_injective h)
  rw [← he, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi]
  simp [f, f', abs_of_pos, exp_pos]

/-- A power of exp(-t) times the Jacobian factor. -/
theorem exp_shift {u : ℕ} (hu : 0 < u) (i : ℕ) (t : ℝ) :
    exp (-t) * exp (-t)^(u-1+i) = exp (-(((u+i : ℕ) : ℝ) * t)) := by
  rw [← pow_succ', show u-1+i+1 = u+i by omega, ← exp_nat_mul, mul_neg]

/-- On the open half-line the transformed integrand consists of a
geometric tail and n elementary Laplace moments. -/
theorem input_form (k n : ℕ) {u : ℕ} (hu : 0 < u) {t : ℝ} (ht : 0 < t) :
    exp (-t) * (aeval (exp (-t)) (input k u n) * (-log (exp (-t)))^(k+2) /
      (1-exp (-t))) =
    (Z n : ℝ) * (monoLap (k+2) u t / (1-exp (-t))) +
      ∑ i ∈ range n, (c k n u i : ℝ) * monoLap (k+2) (u+i) t := by
  have hz : 1-exp (-t) ≠ 0 := sub_ne_zero.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)).ne'
  have er (a : ℚ) : algebraMap ℚ ℝ a = (a : ℝ) := rfl
  simp only [input, map_add, map_mul, map_sum, map_pow, map_sub, map_one, aeval_C,
    aeval_X, er, log_exp, neg_neg, add_mul, add_div, mul_add,
    mul_div_assoc', mul_assoc]
  rw [mul_left_comm (exp (-t)) (1-exp (-t)), mul_div_cancel_left₀ _ hz]
  simp only [mul_sum, sum_mul]
  congr 1
  · rw [monoLap, ← show exp (-t) * exp (-t)^(u-1) = exp (-((u : ℝ) * t))
      from by simpa using exp_shift hu 0 t]
    ring
  · apply sum_congr rfl
    intro i _
    rw [monoLap, ← exp_shift hu i t]
    ring

/-- The integrated finite part is exactly the correction array. -/
theorem input_correction (k n : ℕ) {u : ℕ} (hu : 0 < u) :
    (∫ t in Ioi (0 : ℝ), ∑ i ∈ range n, (c k n u i : ℝ) * monoLap (k+2) (u+i) t) =
      (k+2).factorial * (edge k n u : ℝ) := by
  rw [integral_finsetSum, edge_weights k n hu]
  · push_cast
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [integral_const_mul, mono_integral _ (by omega), Nat.cast_add]
    ring
  · intro i _
    exact Integrable.const_mul (mono_integrable _ (by omega : 0 < u+i)) _

/-- Both integral and quotient give the same error, including its sign. -/
theorem input_integral (k n : ℕ) {u : ℕ} (hu : 0 < u) :
    integralI (k+2) (input k u n) = J k u n := by
  rw [integralI, log_substitution]
  have he := setIntegral_congr_fun (μ := volume) measurableSet_Ioi
    (f := fun t => exp (-t) * (aeval (exp (-t)) (input k u n) *
      (-log (exp (-t)))^(k+2) / (1-exp (-t))))
    (g := fun t => (Z n : ℝ) * (monoLap (k+2) u t / (1-exp (-t))) +
      ∑ i ∈ range n, (c k n u i : ℝ) * monoLap (k+2) (u+i) t)
    (fun _ ht => input_form k n hu ht)
  rw [he, integral_add, integral_const_mul, tail_integral (by omega) hu,
    input_correction k n hu, rectangle k n hu, R]
  · push_cast
    have hz : (Z n : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr (Z_ne n)
    have hf : ((k+2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
    ring
  · exact Integrable.const_mul (tail_integrable (by omega) hu) _
  · exact integrable_finsetSum _ fun i _ =>
      Integrable.const_mul (mono_integrable _ (by omega : 0 < u+i)) _

end OddZeta.Kernel

/-! ## The centered-kernel version of the integral (§2) -/

namespace OddZeta.Kernel
open Real MeasureTheory Polynomial Finset Set

/-- W_h expansion of the centered derivative on the half-line. -/
noncomputable def lapL (n : ℕ) (t : ℝ) : ℝ :=
  ∑ h ∈ range 4, t^(h+1) * aeval (exp (-t)) (W n h)

/-- Finite combination of elementary moments arising after polynomial division. -/
noncomputable def finiteLap (k u n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ range n, ∑ h ∈ range 4, (U n i h : ℝ) * monoLap (k+h) (u+i) t

/-- A simple formula for evaluation of a coefficient polynomial. -/
theorem aeval_poly (n : ℕ) (a : ℕ → ℚ) (x : ℝ) :
    aeval x (poly n a) = ∑ i ∈ range n, (a i : ℝ) * x^i := by
  have e (q : ℚ) : algebraMap ℚ ℝ q = (q : ℝ) := rfl
  simp only [poly, map_sum, map_mul, aeval_C, e, map_pow, aeval_X]

/-- At the endpoint the isolated term has exactly degree three in t. -/
theorem lapL_parts (n : ℕ) (t : ℝ) :
    lapL n t = (Z n : ℝ) * t^3 + (1-exp (-t)) *
      ∑ h ∈ range 4, t^(h+1) * ∑ i ∈ range n, (U n i h : ℝ) * exp (-t)^i := by
  have e (q : ℚ) : algebraMap ℚ ℝ q = (q : ℝ) := rfl
  have hg : lapL n t = ∑ h ∈ range 4,
      ((if h = 2 then (Z n : ℝ) * t^3 else 0) +
       (1-exp (-t)) * (t^(h+1) * ∑ i ∈ range n, (U n i h : ℝ) * exp (-t)^i)) := by
    unfold lapL
    apply sum_congr rfl
    intro h hh
    rw [W_decomp n h (mem_range.mp hh), map_add, map_mul, map_sub, map_one,
      aeval_X, aeval_C, e, quotient, aeval_poly]
    split_ifs with he
    · subst h
      ring
    · simp only [Rat.cast_zero]
      ring
  rw [hg, sum_add_distrib, ← mul_sum]
  simp

/-- The centered integral splits into the surviving cubic term and a finite sum. -/
theorem split_integrand (k u n : ℕ) (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    t^(k-1) * exp (-((u : ℝ)*t)) * lapL n t / (1-exp (-t)) =
      (Z n : ℝ) * (monoLap (k+2) u t / (1-exp (-t))) + finiteLap k u n t := by
  have hn : 1-exp (-t) ≠ 0 := sub_ne_zero.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)).ne'
  rw [lapL_parts, mul_add, add_div,
    mul_left_comm _ (1-exp (-t)), mul_div_cancel_left₀ _ hn]
  congr 1
  · rw [monoLap, show k+2 = k-1+3 by omega, pow_add]
    ring
  · rw [finiteLap, sum_comm (s := range n)]
    simp only [mul_sum]
    apply sum_congr rfl
    intro h _
    apply sum_congr rfl
    intro i _
    rw [monoLap, show k+h = k-1+(h+1) by omega, pow_add, Nat.cast_add, add_mul, neg_add,
      exp_add, ← exp_nat_mul, mul_neg]
    ring

/-- All finite-part summands are integrable. -/
theorem finiteLap_integrable (k n : ℕ) {u : ℕ} (hu : 0 < u) :
    IntegrableOn (finiteLap k u n) (Ioi 0) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun _ _ =>
    Integrable.const_mul (mono_integrable _ (by omega : 0 < u+i)) _

/-- Factorials match the input weights also in the second integral. -/
theorem finiteLap_integral (k n : ℕ) {u : ℕ} (hu : 0 < u) :
    (∫ t in Ioi (0 : ℝ), finiteLap k u n t) =
      (k+2).factorial * (edge k n u : ℝ) := by
  unfold finiteLap
  rw [integral_finsetSum, edge_finite k n hu]
  · unfold beta
    push_cast
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [integral_finsetSum, mul_sum]
    · apply sum_congr rfl
      intro h _
      rw [integral_const_mul, mono_integral _ (by omega), Nat.cast_add]
      have hf : ((k+2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp
    · intro h _
      exact Integrable.const_mul (mono_integrable _ (by omega : 0 < u+i)) _
  · intro i _
    exact integrable_finsetSum _ fun _ _ =>
      Integrable.const_mul (mono_integrable _ (by omega : 0 < u+i)) _

/-- The full chain of integral and series identities for order k+3 ≥ 4. -/
theorem two_integrals (k n : ℕ) {u : ℕ} (hk : 0 < k) (hu : 0 < u) :
    let value := (∫ t in Ioi (0 : ℝ),
      t^(k-1) * exp (-((u : ℝ)*t)) * lapL n t / (1-exp (-t))) / (k+2).factorial
    0 < integralI (k+2) (input k u n) ∧
      integralI (k+2) (input k u n) = value ∧ value = (Z n : ℝ) *
        (zetaReal (k+3) - R k u n) := by
  intro value
  rw [input_integral k n hu]
  refine ⟨J_pos k n hu, ?_⟩
  have he : value = (Z n : ℝ) * (zetaReal (k+3) - R k u n) := by
    unfold value
    rw [setIntegral_congr_fun measurableSet_Ioi (fun _ ht => split_integrand k u n hk ht),
      integral_add, integral_const_mul, tail_integral (by omega) hu,
      finiteLap_integral k n hu, R]
    · push_cast
      have hz : (Z n : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr (Z_ne n)
      have hf : ((k+2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp
      ring
    · exact Integrable.const_mul (tail_integrable (by omega) hu) _
    · exact finiteLap_integrable k n hu
  exact ⟨(rectangle k n hu).trans he.symm, he⟩

end OddZeta.Kernel

/-! ## The kernel, its ordinary derivative and all Laplace moments -/

namespace OddZeta.Kernel
open Real MeasureTheory Polynomial Finset Set

/-- The inverse transform with the exact partial fractions of F. -/
noncomputable def lapK (n : ℕ) (t : ℝ) : ℝ :=
  ∑ h ∈ range 4, t^h * aeval (exp (-t)) (V n h)

/-- Termwise derivative including the contribution of the exponential. -/
theorem lapK_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (lapK n) (∑ h ∈ range 4,
      ((h : ℝ) * t^(h-1) * aeval (exp (-t)) (V n h) -
      t^h * exp (-t) * aeval (exp (-t)) (derivative (V n h)))) t := by
  unfold lapK
  apply HasDerivAt.fun_sum
  intro h _
  have hg : HasDerivAt (fun x : ℝ => exp (-x)) (-exp (-t)) t := by
    simpa using (hasDerivAt_id' t).neg.exp
  convert ((hasDerivAt_id' t).pow h).mul
    (((V n h).hasDerivAt_aeval (exp (-t))).comp t hg) using 1
  · rfl
  · simp only [Function.comp_apply, Pi.pow_apply]
    ring

/-- The formal expression W agrees with the ordinary centered derivative. -/
theorem lapL_eq (n : ℕ) (t : ℝ) :
    lapL n t = t * (deriv (lapK n) t + (n : ℝ) / 2 * lapK n t) := by
  have e (q : ℚ) : algebraMap ℚ ℝ q = (q : ℝ) := rfl
  let f := fun h : ℕ => (h : ℝ) * t^(h-1) * aeval (exp (-t)) (V n h)
  have hf : (∑ h ∈ range 4, f h) = ∑ h ∈ range 4, f (h+1) := by
    have h := sum_range_succ' f 4
    rw [sum_range_succ] at h
    have he : f 4 = 0 := by simp [f, V_four]
    have he' : f 0 = 0 := by simp [f]
    simpa only [he, he', add_zero] using h
  rw [lapL, (lapK_deriv n t).deriv, sum_sub_distrib, hf, lapK, mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro h _
  simp only [W, f, map_add, map_mul, map_sub, aeval_C, aeval_X, e, Rat.cast_natCast,
    Rat.cast_div, Rat.cast_ofNat, Nat.add_sub_cancel, pow_succ]
  ring

/-- Multiplying by an exponential and a power again gives a finite elementary sum. -/
theorem weighted_K (d n u : ℕ) (t : ℝ) :
    t^d * exp (-((u : ℝ)*t)) * lapK n t =
      ∑ h ∈ range 4, ∑ i ∈ range (n+1), (A n i h : ℝ) / h.factorial *
        monoLap (d+h) (u+i) t := by
  simp only [lapK, V, aeval_poly, Rat.cast_div, Rat.cast_natCast, mul_sum]
  apply sum_congr rfl
  intro h _
  apply sum_congr rfl
  intro i _
  rw [monoLap, pow_add, Nat.cast_add, add_mul, neg_add, exp_add, ← exp_nat_mul, mul_neg]
  ring

/-- Absolute integrability of each weighted moment. -/
theorem lapK_integrable (d n : ℕ) {u : ℕ} (hu : 0 < u) :
    IntegrableOn (fun t => t^d * exp (-((u : ℝ)*t)) * lapK n t) (Ioi 0) := by
  simp_rw [weighted_K]
  exact integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun i _ =>
    Integrable.const_mul (mono_integrable _ (by omega : 0 < u+i)) _

/-- The moment at each pole. -/
theorem lapK_pole (d h u : ℕ) (hu : 0 < u) (a : ℚ) :
    (∫ t in Ioi (0 : ℝ), (a : ℝ) / h.factorial * monoLap (d+h) u t) =
      d.factorial * ((a * PowerSeries.coeff d (pole u ^ (h+1)) : ℚ) : ℝ) := by
  rw [integral_const_mul, mono_integral _ hu, pole_pow, Nat.cast_choose ℚ (by omega : h ≤ h+d),
    Nat.add_sub_cancel_left, add_comm d h, show h+1+d = h+d+1 by omega]
  push_cast
  have h1 : (h.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero h)
  have h2 : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  field_simp

/-- Every raw Laplace moment is an ordinary Taylor coefficient of F. -/
theorem lapK_moment (d n : ℕ) {u : ℕ} (hu : 0 < u) :
    (∫ t in Ioi (0 : ℝ), t^d * exp (-((u : ℝ)*t)) * lapK n t) =
      d.factorial * ((PowerSeries.coeff d (F n u) : ℚ) : ℝ) := by
  simp_rw [weighted_K]
  simp_rw [sum_comm (s := range 4) (t := range (n+1))]
  rw [integral_finsetSum, F_eq n hu, pf]
  · simp only [map_sum, PowerSeries.coeff_C_mul, Rat.cast_sum, mul_sum]
    apply sum_congr rfl
    intro i _
    have hi : 0 < u+i := by omega
    have hx (h : ℕ) : IntegrableOn (fun t =>
        (A n i h : ℝ) / h.factorial * monoLap (d+h) (u+i) t) (Ioi 0) :=
      Integrable.const_mul (mono_integrable _ hi) _
    simp_rw [← lapK_pole _ _ _ hi]
    exact (integral_finsetSum _ (fun h _ => hx h))
  · intro i _
    exact integrable_finsetSum _ fun _ _ =>
      Integrable.const_mul (mono_integrable _ (by omega : 0 < u+i)) _

end OddZeta.Kernel

/-! ## Positivity from coefficient inversion (§§2, 4)

For each t and large integer u take coefficient floor(tu) and multiply by
u^(floor(tu)+1). On a single pole this converges to its inverse Laplace
function. This gives a direct proof of positivity for the exact finite sum
without presupposing uniqueness of a Laplace transform.
-/

namespace OddZeta.Kernel
open Real Filter Topology Finset PowerSeries

/-- Coefficient sampled at scaled time t. -/
noncomputable def sample (t : ℝ) (u : ℕ) : ℕ := ⌊t * (u : ℝ)⌋₊

/-- The floor loses less than one at scale u. -/
theorem sample_limit {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun u : ℕ => (sample t u : ℝ) / u) atTop (𝓝 t) :=
  (tendsto_nat_floor_mul_div_atTop ht).comp tendsto_natCast_atTop_atTop

/-- One-step identity for a rising binomial. -/
theorem choose_step (h k : ℕ) :
    ((h+1+k).choose (h+1) : ℝ) * (h+1 : ℝ) =
      ((h+k).choose h : ℝ) * ((h : ℝ)+1+k) := by
  have hc := Nat.choose_succ_right_eq (h+1+k) h
  rw [show h+1+k-h = k+1 by omega] at hc
  have hd := Nat.choose_mul_succ_eq (h+k) h
  rw [show h+k+1-h = k+1 by omega, show h+k+1 = h+1+k by omega] at hd
  exact_mod_cast hc.trans hd.symm

/-- Scaling of the binomial numerators. -/
theorem choose_limit {t : ℝ} (ht : 0 ≤ t) (h : ℕ) :
    Tendsto (fun u : ℕ => ((h+sample t u).choose h : ℝ) / (u : ℝ)^h) atTop
      (𝓝 (t^h / h.factorial)) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have he : Tendsto (fun u : ℕ => ((h : ℝ)+1+sample t u) / u) atTop (𝓝 t) := by
      simp only [add_div]
      simpa only [zero_add, add_div] using
        ((tendsto_const_nhds (x := (h : ℝ)+1)).div_atTop
          tendsto_natCast_atTop_atTop).add (sample_limit ht)
    have hf := (ih.mul he).div_const ((h : ℝ)+1)
    rw [show t^h / (h.factorial : ℝ) * t / ((h : ℝ)+1) =
        t^(h+1) / ((h+1).factorial : ℝ) by
          rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
            div_mul_eq_mul_div, div_div, mul_comm ((h : ℝ)+1)]] at hf
    apply hf.congr'
    filter_upwards [eventually_gt_atTop 0] with u hu
    have hu' : (u : ℝ) ≠ 0 := by positivity
    change _ = ((h+1+sample t u).choose (h+1) : ℝ) / (u : ℝ)^(h+1)
    rw [pow_succ]
    field_simp
    rw [mul_comm ((h : ℝ)+1)]
    exact (choose_step h _).symm

/-- The geometric part of the inversion limit. -/
theorem geometric_limit {t : ℝ} (ht : 0 ≤ t) (h i : ℕ) :
    Tendsto (fun u : ℕ => (1 + (i : ℝ)/u)^(h+1+sample t u)) atTop
      (𝓝 (exp (i*t))) := by
  have he : Tendsto (fun u : ℕ => ((h+1+sample t u : ℕ) : ℝ) / u) atTop (𝓝 t) := by
    simp only [Nat.cast_add, Nat.cast_one, add_div]
    simpa only [zero_add] using ((((tendsto_const_nhds (x := (h : ℝ))).div_atTop
      tendsto_natCast_atTop_atTop).add tendsto_one_div_atTop_nhds_zero_nat).add (sample_limit ht))
  rw [Real.exp_mul]
  apply ((tendsto_one_add_div_pow_exp (i : ℝ)).rpow he
    (Or.inl (exp_pos _).ne')).congr'
  filter_upwards [eventually_gt_atTop 0] with u hu
  rw [← rpow_natCast_mul (by positivity), mul_div_cancel₀ _ (by positivity), rpow_natCast]

/-- Exact scaled coefficient of one inverse power. -/
theorem scaled_pole (h i k : ℕ) {u : ℕ} (hu : 0 < u) :
    (u : ℝ)^(k+1) * ((coeff k (pole (u+i)^(h+1)) : ℚ) : ℝ) =
      (((h+k).choose h : ℝ) / (u : ℝ)^h) / (1 + (i : ℝ)/u)^(h+1+k) := by
  rw [pole_pow]
  push_cast
  have hz : (u : ℝ) ≠ 0 := by positivity
  rw [show 1 + (i : ℝ)/u = ((u : ℝ)+i)/u by field_simp, div_pow, div_div_eq_mul_div,
    pow_add (u : ℝ) (h+1) k, pow_succ (u : ℝ) h, pow_succ (u : ℝ) k]
  field_simp

/-- Single-pole inversion for all positive real times. -/
theorem pole_limit {t : ℝ} (ht : 0 ≤ t) (h i : ℕ) :
    Tendsto (fun u : ℕ => (u : ℝ)^(sample t u + 1) *
      ((coeff (sample t u) (pole (u+i)^(h+1)) : ℚ) : ℝ)) atTop
      (𝓝 (t^h / h.factorial * exp (-((i : ℝ)*t)))) := by
  rw [exp_neg, ← div_eq_mul_inv]
  apply ((choose_limit ht h).div (geometric_limit ht h i) (exp_pos _).ne').congr'
  filter_upwards [eventually_gt_atTop 0] with u hu
  exact (scaled_pole h i _ hu).symm

end OddZeta.Kernel

/-! ## Pointwise bounds for the inverse transform -/

namespace OddZeta.Kernel
open Real Filter Topology Finset PowerSeries

/-- The finite sum of all the single-pole limits. -/
theorem lapK_limit {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    Tendsto (fun u : ℕ => (u : ℝ)^(sample t u + 1) *
      ((coeff (sample t u) (F n u) : ℚ) : ℝ)) atTop (𝓝 (lapK n t)) := by
  have h : ∀ᶠ u : ℕ in atTop, F n u = pf (n+1) (A n) u :=
    (eventually_gt_atTop 0).mono fun _ hu => F_eq n hu
  have h' := (show (fun u : ℕ => (u : ℝ)^(sample t u + 1) *
      ((coeff (sample t u) (F n u) : ℚ) : ℝ)) =ᶠ[atTop]
      (fun u : ℕ => (u : ℝ)^(sample t u + 1) *
      ((coeff (sample t u) (pf (n+1) (A n) u) : ℚ) : ℝ)) from
      h.mono fun u hu => by simp only [hu])
  apply Tendsto.congr' h'.symm
  simp only [pf, map_sum, coeff_C_mul, Rat.cast_sum, Rat.cast_mul, lapK,
    V, aeval_poly, Rat.cast_div, Rat.cast_natCast, mul_sum]
  rw [sum_comm (s := range 4)]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro h _
  convert (pole_limit ht h i).const_mul (A n i h : ℝ) using 2
  · ring
  · rw [← mul_neg, exp_nat_mul]
    ring

/-- Every Taylor coefficient of F is strictly positive. -/
theorem F_positive (n : ℕ) {u : ℕ} (hu : 0 < u) (k : ℕ) :
    0 < coeff k (F n u) :=
  coeff_pos_mul (pole_pow_pos hu 3) (tail_nonneg n u).1 (tail_nonneg n u).2 k

/-- Multiplicative comparison of two series with nonnegative coefficients. -/
theorem coeff_le_mul {a b f g : ℚ⟦X⟧}
    (ha : ∀ k, 0 ≤ coeff k a) (hg : ∀ k, 0 ≤ coeff k g)
    (hab : ∀ k, coeff k a ≤ coeff k b) (hfg : ∀ k, coeff k f ≤ coeff k g) (k : ℕ) :
    coeff k (a*f) ≤ coeff k (b*g) := by
  rw [coeff_mul, coeff_mul]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hfg _) (ha _) |>.trans
    (mul_le_mul_of_nonneg_right (hab _) (hg _))

/-- The smallest pole coefficient comes from the most distant pole. -/
theorem pole_decreasing (d : ℕ) {u v : ℕ} (hu : 0 < u) (hv : u ≤ v) (k : ℕ) :
    coeff k (pole v^(d+1)) ≤ coeff k (pole u^(d+1)) := by
  rw [pole_pow, pole_pow]
  gcongr

/-- Comparison with the kernel in which all the rates are u+b. -/
theorem F_lower (n b : ℕ) (hb : n ≤ b) {u : ℕ} (hu : 0 < u) (k : ℕ) :
    (n.factorial : ℚ)^4 * coeff k (pole (u+b)^(4*n+3+1)) ≤ coeff k (F n u) := by
  induction n generalizing k with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, one_pow, one_mul, F_zero]
    exact pole_decreasing 3 hu (by omega) k
  | succ n ih =>
    let a : ℚ⟦X⟧ := pole (u+b)^4
    let f := C ((n.factorial : ℚ)^4) * pole (u+b)^(4*n+3+1)
    have he : ∀ j, coeff j f ≤ coeff j (F n u) := by
      intro j
      rw [show f = _ from rfl, coeff_C_mul]
      exact ih (by omega) j
    have hp : ∀ j, coeff j a ≤ coeff j (pole (u+(n+1))^4) :=
      pole_decreasing 3 (by omega) (by omega)
    have hmul := coeff_le_mul (fun j => (pole_pow_pos (by omega : 0 < u+b) 3 j).le)
      (fun j => (F_positive n hu j).le) hp he k
    have eq : a * f = C ((n.factorial : ℚ)^4) * pole (u+b)^(4*(n+1)+3+1) := by
      rw [show 4*(n+1)+3+1 = 4+(4*n+3+1) by omega, pow_add, mul_left_comm]
    change coeff k (a*f) ≤ _ at hmul
    rw [eq, coeff_C_mul] at hmul
    rw [F_succ, mul_assoc, ← map_natCast (C (R := ℚ)) (n+1), ← map_pow,
      coeff_C_mul, Nat.factorial_succ, Nat.cast_mul, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left hmul (by positivity)

/-- A pointwise, strictly positive lower bound for the kernel. -/
theorem lapK_lower (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (n.factorial : ℝ)^4 * (t^(4*n+3) / (4*n+3).factorial * exp (-((n : ℝ)*t))) ≤
      lapK n t := by
  apply le_of_tendsto_of_tendsto ((pole_limit ht (4*n+3) n).const_mul
    ((n.factorial : ℝ)^4)) (lapK_limit ht n)
  filter_upwards [eventually_gt_atTop 0] with u hu
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast F_lower n n le_rfl hu (sample t u)

/-- The sign of the density is proved from the explicit partial-fraction formula. -/
theorem lapK_pos (n : ℕ) {t : ℝ} (ht : 0 < t) : 0 < lapK n t :=
  lt_of_lt_of_le (by positivity) (lapK_lower n ht.le)

end OddZeta.Kernel

/-! ## Uniform coefficient bounds independent of the convolution order

The identity 1-r^4=(1-r)(1+r+r^2+r^3), with r=c/(u+c-X),
removes one initial pole. The telescoping product can therefore only
decrease each coefficient of a kernel with an initial pole.
-/

namespace OddZeta.Kernel
open PowerSeries

/-- A normalized single pole with its numerator. -/
noncomputable def factor (c u : ℕ) : ℚ⟦X⟧ := c * pole (u+c)

/-- A complementary factor produces one copy of D. -/
theorem one_sub_factor (c : ℕ) {u : ℕ} (hu : 0 < u) :
    1 - factor c u = D u * pole (u+c) := by
  have h := D_pole (by omega : 0 < u+c)
  rw [D_add, add_mul] at h
  exact sub_eq_of_eq_add h.symm

/-- The four terms of the finite geometric sum are coefficientwise nonnegative. -/
theorem geo_nonneg (c : ℕ) {u : ℕ} (hu : 0 < u) (k : ℕ) :
    0 ≤ coeff k (1 + factor c u + factor c u ^ 2 + factor c u ^ 3) := by
  have hp : ∀ j, 0 ≤ coeff j (factor c u) := by
    intro j
    rw [factor, coeff_natCast_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (pole_pos (by omega) _).le
  have he (j : ℕ) : 0 ≤ coeff j (1 : ℚ⟦X⟧) := by rw [coeff_one]; split <;> norm_num
  have h2 : ∀ j, 0 ≤ coeff j (factor c u ^ 2) := by
    rw [pow_two]
    exact coeff_nonneg_mul hp hp
  simp only [map_add, pow_succ _ 2]
  exact add_nonneg (add_nonneg (add_nonneg (he k) (hp k)) (h2 k))
    (coeff_nonneg_mul h2 hp k)

/-- The exact difference in going from n to n+1. -/
theorem tail_gap (d n : ℕ) {u : ℕ} (hu : 0 < u) :
    pole u ^ (d+1) * tail n u - pole u ^ (d+1) * tail (n+1) u =
      (pole u ^ d * tail n u) * pole (u+(n+1)) *
       (1 + factor (n+1) u + factor (n+1) u ^ 2 + factor (n+1) u ^ 3) := by
  let a := factor (n+1) u
  have ht : tail (n+1) u = a^4 * tail n u := by
    unfold a factor
    rw [tail, mul_pow]
  have hp : pole u * (1-a) = pole (u+(n+1)) := by
    rw [one_sub_factor _ hu, ← mul_assoc, mul_comm (pole u), D_pole hu, one_mul]
  rw [ht]
  change _ = _ * pole (u+(n+1)) * (1 + a + a ^ 2 + a ^ 3)
  rw [← hp, pow_succ]
  ring

/-- The coefficients decrease with n and are bounded by the single pole. -/
theorem tail_dominated (d n : ℕ) {u : ℕ} (hu : 0 < u) (k : ℕ) :
    coeff k (pole u ^ (d+1) * tail n u) ≤ coeff k (pole u ^ (d+1)) := by
  induction n with
  | zero => simp [tail]
  | succ n ih =>
    apply le_trans _ ih
    rw [← sub_nonneg, ← map_sub, tail_gap d n hu]
    have he : ∀ j, 0 ≤ coeff j (pole u ^ d) := by
      intro j
      cases d with
      | zero => rw [pow_zero, coeff_one]; split <;> norm_num
      | succ d => exact (pole_pow_pos hu d j).le
    exact coeff_nonneg_mul
      (coeff_nonneg_mul (coeff_nonneg_mul he (tail_nonneg n u).1)
        (fun j => (pole_pos (by omega) j).le)) (geo_nonneg _ hu) k

/-- Uniform bound on the order-seven summand, sharper than the one needed
to show the nonvanishing of the smaller rational row. -/
theorem seven_bound {n u : ℕ} (hu : 0 < u) (hn : n ≤ u) :
    term 4 n u ≤ (13/12 : ℚ) * (1 / (u : ℚ)^7) := by
  have h2 := tail_dominated 2 n hu 4
  have h3 := tail_dominated 3 n hu 4
  rw [term, G_positive_form n hu, add_mul, mul_assoc, mul_assoc, map_add,
    coeff_natCast_mul, show (2 : ℚ⟦X⟧) = C (2 : ℚ) from (map_ofNat _ _).symm,
    coeff_C_mul]
  apply le_trans (div_le_div_of_nonneg_right (add_le_add
    (mul_le_mul_of_nonneg_left h2 (by norm_num))
    (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))) (scale_pos 4).le)
  rw [pole_pow, pole_pow]
  norm_num [Nat.choose, scale]
  have hn' : (n : ℚ) ≤ u := by exact_mod_cast hn
  have hp : 0 < (u : ℚ) := by positivity
  field_simp
  linarith

end OddZeta.Kernel

/-! ## Nonvanishing of the rational row in the residue formula (§5) -/

namespace OddZeta.Kernel

/-- For all n and starting points at least n, the seventh-order error
integral itself is uniformly bounded by 13/12 times the zeta value. -/
theorem J_seven_bound {n u : ℕ} (hu : 0 < u) (hn : n ≤ u) :
    J 4 u n ≤ 13/12 * zetaReal 7 := by
  rw [rectangle 4 n hu]
  apply hasSum_le _ (J_hasSum 4 n hu)
    ((zetaReal_summable (by decide : 1 < 7)).hasSum.mul_left (13/12))
  intro j
  have h := Rat.cast_le (K := ℝ) |>.mpr (seven_bound (by omega : 0 < u+j)
    (by omega : n ≤ u+j))
  push_cast at h
  apply h.trans
  have hu' : 1 ≤ (u : ℝ) := by exact_mod_cast hu
  rw [add_comm (j : ℝ) 1]
  gcongr

/-- The positive sign of Z forces the central binomial coefficient to be
at least six for a nonzero order. -/
theorem Z_sign_gap {n : ℕ} (hn : 0 < n) :
    (Z n : ℝ) < 0 ∨ 13/12 < (Z n : ℝ) := by
  unfold Z
  push_cast
  rcases neg_one_pow_eq_or ℝ n with h | h
  · right
    have hne : n ≠ 1 := by
      rintro rfl
      norm_num at h
    have hg := Nat.centralBinom_strictMono.monotone (show 2 ≤ n by omega)
    rw [show Nat.centralBinom 2 = 6 by decide] at hg
    have hg' : (6 : ℝ) ≤ n.centralBinom := by exact_mod_cast hg
    rw [h]
    linarith
  · left
    have hp : 0 < (n.centralBinom : ℝ) := Nat.cast_pos.mpr (Nat.centralBinom_pos n)
    rw [h]
    linarith

/-- The smaller non-carry row is strictly positive for all m>0. -/
theorem smaller_pos (m : ℕ) (hm : 0 < m) : 0 < R 4 (m+1) m := by
  have hp : 0 < zetaReal 7 := zetaReal_pos (by decide)
  have he : J 4 (m+1) m = (Z m : ℝ) * (zetaReal 7 - (R 4 (m+1) m : ℝ)) :=
    rectangle 4 m (by omega)
  suffices h : 0 < (R 4 (m+1) m : ℝ) by exact_mod_cast h
  by_contra! h
  have hr : zetaReal 7 ≤ zetaReal 7 - (R 4 (m+1) m : ℝ) := by linarith
  rcases Z_sign_gap hm with hz | hz
  · exact (not_lt_of_ge ((mul_nonpos_of_nonpos_of_nonneg hz.le
      (hp.le.trans hr))) (he ▸ J_pos 4 m (by omega : 0 < m+1)))
  · have hlt : 13/12 * zetaReal 7 < J 4 (m+1) m := by
      rw [he]
      exact mul_lt_mul_of_pos_right hz hp |>.trans_le
        (mul_le_mul_of_nonneg_left hr (by linarith))
    exact (not_lt_of_ge (J_seven_bound (by omega) (by omega))) hlt

end OddZeta.Kernel

/-! ## The integral for an arbitrary rational polynomial (§2)

A finite expansion at x=exp(−t) reduces an arbitrary polynomial to
geometric tails. The order in integralI is d=s−1.
-/

namespace OddZeta.Kernel.Den
open Real MeasureTheory Polynomial Finset Set

/-- Term-by-term decomposition of the transformed integrand. -/
theorem arbitrary_expansion (d : ℕ) {P : ℚ[X]} {N : ℕ} (hN : P.natDegree < N) (t : ℝ) :
    exp (-t) * (aeval (exp (-t)) P * (-log (exp (-t)))^d / (1-exp (-t))) =
      ∑ i ∈ range N, (P.coeff i : ℝ) * (monoLap d (i+1) t / (1-exp (-t))) := by
  have ha (q : ℚ) : algebraMap ℚ ℝ q = (q:ℝ) := rfl
  rw [aeval_eq_sum_range' hN, log_exp, neg_neg, sum_mul, sum_div, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Algebra.smul_def, ha, monoLap, ← mul_neg, exp_nat_mul, pow_succ]
  ring

/-- The harmonic correction formula for every polynomial, allowing zero padding. -/
theorem arbitrary_integral {d : ℕ} (hd : 0 < d) {P : ℚ[X]} {N : ℕ}
    (hN : P.natDegree < N) :
    integralI d P = ((P.eval 1 : ℚ):ℝ)*zetaReal (d+1) -
      ∑ i ∈ range N, (P.coeff i : ℝ) * (H (d+1) i : ℝ) := by
  rw [integralI, log_substitution]
  simp_rw [arbitrary_expansion d hN]
  have hi (i : ℕ) (_ : i ∈ range N) :
      IntegrableOn (fun t => (P.coeff i : ℝ) * (monoLap d (i+1) t / (1-exp (-t)))) (Ioi 0) :=
    Integrable.const_mul (tail_integrable hd (Nat.succ_pos i)) _
  have he : ((P.eval 1 : ℚ):ℝ) = ∑ i ∈ range N, (P.coeff i : ℝ) := by
    rw [eval_eq_sum_range' hN]
    simp only [one_pow, mul_one, Rat.cast_sum]
  rw [integral_finsetSum _ hi, sum_div, he, sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [integral_const_mul, tail_integral hd (Nat.succ_pos i), Nat.succ_sub_one]
  have hf : (d.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- A canonical choice of range works for the zero polynomial as well. -/
theorem integral_formula {d : ℕ} (hd : 0 < d) (P : ℚ[X]) :
    integralI d P = ((P.eval 1 : ℚ):ℝ)*zetaReal (d+1) -
      ∑ i ∈ range (P.natDegree+1), (P.coeff i : ℝ) * (H (d+1) i : ℝ) :=
  arbitrary_integral hd (Nat.lt_succ_self _)

/-- The original infinite quotient series equals the integral, for arbitrary P. -/
theorem arbitrary_quotient {d : ℕ} (hd : 0 < d) {P : ℚ[X]} {k : ℕ}
    (hk : P.natDegree ≤ k+1) :
    HasSum (fun j : ℕ =>
      ((kernel (fun i => (P.coeff i:ℝ)) k * (C (1/((j:ℝ)+1)^(d+1)) * X^j)) /ₘ
        (X-C 1)).coeff k) (integralI d P) := by
  have hb : P.natDegree < k+2 := by omega
  have he : ((P.eval 1 : ℚ):ℝ) = ∑ i ∈ range (k+2), (P.coeff i : ℝ) := by
    rw [eval_eq_sum_range' hb]
    simp only [one_pow, mul_one, Rat.cast_sum]
  rw [arbitrary_integral hd hb, he]
  simp only [H, Rat.cast_sum, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_add, Rat.cast_natCast]
  exact quotient_zeta_series _ (by omega) _ _

/-- A bound for the weights independent of the summation index. -/
theorem weight_bound (b : ℕ → ℝ) (k j : ℕ) :
    |weight b k j| ≤ ∑ i ∈ range (k+2), |b i| := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  by_cases h : i ≤ j
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, abs_zero]
    exact abs_nonneg _

/-- The weights stabilize at the endpoint value of the rational polynomial. -/
theorem weight_stable {P : ℚ[X]} {k j : ℕ} (hk : P.natDegree ≤ k+1) (hj : k+1 ≤ j) :
    weight P.coeff k j = P.eval 1 := by
  rw [weight, eval_eq_sum_range' (by omega : P.natDegree < k+2)]
  apply sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [ite_eq_left (by omega), one_pow, mul_one]

/-- Absolute convergence on the original unit interval, including at both ends. -/
theorem integral_converges {d : ℕ} (hd : 0 < d) (P : ℚ[X]) :
    IntegrableOn (fun x : ℝ => aeval x P * (-log x)^d / (1-x)) (Ioo 0 1) := by
  let f := fun t : ℝ => exp (-t)
  let f' := fun t : ℝ => -exp (-t)
  have he : f '' Ioi 0 = Set.Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨exp_pos _, exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨-log x, neg_pos.mpr (log_neg hx hx'), by
        change exp (- -log x) = _
        rw [neg_neg, exp_log hx]⟩
  have hf : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt f (f' t) (Ioi 0) t := by
    intro t _
    apply HasDerivAt.hasDerivWithinAt
    simpa [f, f'] using (hasDerivAt_id' t).neg.exp
  have hi : InjOn f (Ioi 0) := fun _ _ _ _ h => neg_injective (exp_injective h)
  rw [← he, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hf hi]
  simp only [f, f', abs_neg, abs_of_pos (exp_pos _), smul_eq_mul,
    arbitrary_expansion d (Nat.lt_succ_self P.natDegree)]
  exact integrable_finsetSum _ fun i _ =>
    Integrable.const_mul (tail_integrable hd (Nat.succ_pos i)) _

/-- The quotient series is absolutely convergent. -/
theorem quotient_converges {d : ℕ} (hd : 0 < d) {P : ℚ[X]} {k : ℕ}
    (hk : P.natDegree ≤ k+1) :
    Summable (fun j : ℕ => ‖((kernel (fun i => (P.coeff i:ℝ)) k *
      (C (1/((j:ℝ)+1)^(d+1)) * X^j)) /ₘ (X-C 1)).coeff k‖) :=
  (arbitrary_quotient hd hk).summable.norm

end OddZeta.Kernel.Den

#lint+ docBlameThm
