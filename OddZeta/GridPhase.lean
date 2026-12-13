module

import Batteries.Tactic.Lint
public import OddZeta.Integrals
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
public import OddZeta.Moments
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
public import OddZeta.Expansion
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import OddZeta.Arithmetic

/-! # OddZeta.GridPhase · v0.2.0 -/

@[expose] public section

/-! ## Formal logarithmic derivative of the moment series (§4) -/

namespace OddZeta.Kernel
open PowerSeries Finset

/-- Differentiating the reciprocal linear factor formally. -/
theorem pole_deriv {u : ℕ} (hu : 0 < u) : derivative (pole u) = pole u ^ 2 := by
  have hd : derivative (D u) = -1 := by rw [D, map_sub, derivative_C, derivative_X, zero_sub]
  have h := congrArg derivative (D_pole hu)
  rw [Derivation.leibniz, hd, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul,
    mul_neg, mul_one, ← sub_eq_add_neg] at h
  calc
    _ = (D u * pole u) * derivative (pole u) := by rw [D_pole hu, one_mul]
    _ = (D u * derivative (pole u)) * pole u := by ring
    _ = _ := by rw [sub_eq_zero.mp h, pow_two]

/-- The factor four comes from the pole multiplicity. -/
theorem pole_four_deriv {u : ℕ} (hu : 0 < u) :
    derivative (pole u ^ 4) = 4 * pole u * pole u ^ 4 := by
  rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, pole_deriv hu]
  norm_num
  ring

/-- The logarithmic derivative has no division inside the power-series ring. -/
theorem F_deriv (n : ℕ) {u : ℕ} (hu : 0 < u) :
    derivative (F n u) = (4 * ∑ i ∈ range (n+1), pole (u+i)) * F n u := by
  induction n with
  | zero => simp [F_zero, pole_four_deriv hu]
  | succ n ih =>
    rw [F_succ, sum_range_succ, ← map_natCast (C (R := ℚ)) (n+1), ← map_pow,
      Derivation.leibniz, Derivation.leibniz, derivative_C, pole_four_deriv (by omega), ih]
    simp only [smul_eq_mul]
    ring

/-- Extension of the coefficients to the real field. -/
noncomputable def liftReal : ℚ⟦X⟧ →+* ℝ⟦X⟧ := PowerSeries.map (algebraMap ℚ ℝ)

/-- The coefficient itself changes only by the rational cast. -/
theorem lift_coeff (p : ℚ⟦X⟧) (k : ℕ) : coeff k (liftReal p) = ((coeff k p : ℚ) : ℝ) :=
  PowerSeries.coeff_map _ _ _

/-- The derivative commutes with this scalar extension. -/
theorem lift_deriv (p : ℚ⟦X⟧) : derivative (liftReal p) = liftReal (derivative p) := by
  ext k
  rw [coeff_derivative, lift_coeff, lift_coeff, coeff_derivative]
  push_cast
  rfl

/-- Exponential of a scalar multiple of the indeterminate. -/
noncomputable def scalarExp (a : ℝ) : ℝ⟦X⟧ :=
  mk (fun k => a^k / k.factorial)

/-- Factorial normalization of the exponential coefficients. -/
theorem scalarExp_coeff (a : ℝ) (k : ℕ) : coeff k (scalarExp a) = a^k / k.factorial :=
  coeff_mk _ _

/-- Its derivative is scalar multiplication. -/
theorem scalarExp_deriv (a : ℝ) : derivative (scalarExp a) = C a * scalarExp a := by
  ext k
  rw [coeff_derivative, coeff_C_mul, scalarExp_coeff, scalarExp_coeff,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- Unnormalized generating series of moments centered at b. -/
noncomputable def shifted (n u : ℕ) (b : ℝ) : ℝ⟦X⟧ :=
  scalarExp (-b) * liftReal (F n u)

/-- Logarithmic derivative of the centered series. -/
noncomputable def cumulants (n u : ℕ) (b : ℝ) : ℝ⟦X⟧ :=
  liftReal (4 * ∑ i ∈ range (n+1), pole (u+i)) - C b

/-- The formal differential equation for centered moments. -/
theorem shifted_deriv (n : ℕ) {u : ℕ} (hu : 0 < u) (b : ℝ) :
    derivative (shifted n u b) = cumulants n u b * shifted n u b := by
  rw [shifted, cumulants, Derivation.leibniz, scalarExp_deriv, map_neg, lift_deriv,
    F_deriv n hu, map_mul]
  simp only [smul_eq_mul]
  ring

/-- Factorial-normalized coefficient extraction. -/
noncomputable def eg (p : ℝ⟦X⟧) (k : ℕ) : ℝ := k.factorial * coeff k p

/-- Multiplication is the binomial convolution. -/
theorem eg_mul (p q : ℝ⟦X⟧) (k : ℕ) :
    eg (p*q) k = ∑ i ∈ range (k+1), (k.choose i : ℝ) * eg p i * eg q (k-i) := by
  rw [eg, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    coeff i p * coeff j q), mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  rw [eg, eg, Nat.cast_choose ℝ (Nat.le_of_lt_succ (mem_range.mp hi))]
  have h1 : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have h2 : ((k-i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- Differentiation removes one factorial. -/
theorem eg_deriv (p : ℝ⟦X⟧) (k : ℕ) : eg (derivative p) k = eg p (k+1) := by
  rw [eg, eg, coeff_derivative, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  ring

end OddZeta.Kernel

/-! ## The actual probability density satisfies the cumulant recurrence -/

namespace OddZeta.Kernel

open PowerSeries Finset MeasureTheory Set

/-- The value of F at the expansion point, in real coordinates. -/
noncomputable def massF (n u : ℕ) : ℝ := ((coeff 0 (F n u) : ℚ) : ℝ)

/-- Its strict positivity follows from the product. -/
theorem massF_pos (n : ℕ) {u : ℕ} (hu : 0 < u) : 0 < massF n u :=
  Rat.cast_pos.mpr (F_positive n hu 0)

/-- Probability density on the diagonal. -/
noncomputable def density (n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-((n : ℝ)*t)) * lapK n t / massF n n

/-- Strict positivity at each positive input. -/
theorem density_pos {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    0 < density n t :=
  div_pos (mul_pos (Real.exp_pos _) (lapK_pos _ ht)) (massF_pos _ hn)

/-- Binomial coefficients of the integrand in a centered moment. -/
theorem density_binomial (n k : ℕ) (b t : ℝ) :
    density n t * (t-b)^k = ∑ i ∈ range (k+1),
      ((k.choose i : ℝ) * (-b)^i / massF n n) *
        (t^(k-i) * Real.exp (-((n : ℝ)*t)) * lapK n t) := by
  rw [density, sub_eq_neg_add, add_pow, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

/-- The exponential tilt keeps every centered power integrable. -/
theorem density_integrable {n : ℕ} (hn : 0 < n) (k : ℕ) (b : ℝ) :
    IntegrableOn (fun t => density n t * (t-b)^k) (Ioi 0) := by
  simp_rw [density_binomial]
  exact integrable_finsetSum _ fun _ _ =>
    Integrable.const_mul (lapK_integrable _ _ hn) _

/-- Centered moments as coefficients, with both factorials and normalization. -/
theorem density_moment {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Asym.moment density n k = eg (shifted n n Asym.center) k / massF n n := by
  unfold Asym.moment Asym.expect
  simp_rw [density_binomial]
  rw [integral_finsetSum, shifted, eg_mul, sum_div]
  · apply sum_congr rfl
    intro i _
    rw [integral_const_mul, lapK_moment _ _ hn, eg, eg, lift_coeff, scalarExp_coeff,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))]
    ring
  · exact fun _ _ => Integrable.const_mul (lapK_integrable _ _ hn) _

/-- The density has mass one. -/
theorem density_mass {n : ℕ} (hn : 0 < n) : Asym.moment density n 0 = 1 := by
  rw [density_moment hn, shifted, eg_mul]
  simp only [Nat.zero_add, sum_range_one, Nat.choose_zero_right, Nat.cast_one, eg,
    Nat.factorial_zero, one_mul, scalarExp_coeff, pow_zero, div_one, Nat.sub_zero, lift_coeff]
  exact div_self (massF_pos n hn).ne'

/-- The logarithmic derivative gives exactly the cumulant convention of §4. -/
theorem cumulant_eq (n j : ℕ) :
    eg (cumulants n n Asym.center) j = Asym.cumul n j := by
  rw [eg, cumulants, map_sub, coeff_C, lift_coeff, show (4 : ℚ⟦X⟧) = C (4 : ℚ) from
    (map_ofNat _ _).symm, coeff_C_mul, map_sum, Asym.cumul, Asym.invSum]
  simp only [pole_coeff, Rat.cast_mul, Rat.cast_sum, Rat.cast_div, Rat.cast_pow,
    Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat]
  by_cases hj : j = 0
  · subst j
    simp
  · rw [ite_eq_right hj]
    ring

/-- Moment-cumulant recursion for the explicit signed-kernel construction. -/
theorem density_recurrence {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Asym.moment density n (k+1) =
      ∑ j ∈ range (k+1), (k.choose j : ℝ) * Asym.cumul n j *
        Asym.moment density n (k-j) := by
  rw [density_moment hn, ← eg_deriv, shifted_deriv _ hn, eg_mul, sum_div]
  apply sum_congr rfl
  intro j _
  rw [cumulant_eq, density_moment hn, mul_div_assoc]

/-- Discharge all assumptions about the distribution, for all n≥1. -/
theorem density_moments : Asym.Moments density where
  nonneg _ hn _ ht := (density_pos hn ht).le
  integrable _ hn k := density_integrable hn k _
  mass _ hn := density_mass hn
  recurrence _ hn k := density_recurrence hn k

end OddZeta.Kernel

/-! ## Boundary terms for the centered integral (§§2, 4) -/

namespace OddZeta.Kernel

open Real Filter Topology Set

/-- No convolution can exceed the kernel at order zero. -/
theorem lapK_upper (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    lapK n t ≤ t^3 / 6 := by
  have he := le_of_tendsto_of_tendsto (lapK_limit ht n) (pole_limit ht 3 0)
  have h : lapK n t ≤ t^3 / (Nat.factorial 3 : ℝ) * exp (-((0 : ℕ) * t)) := by
    apply he
    filter_upwards [eventually_gt_atTop 0] with u hu
    rw [Nat.add_zero]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast tail_dominated 3 n hu (sample t u)
  norm_num [Nat.factorial] at h
  exact h

/-- Reciprocal geometric denominator on the positive half-line. -/
theorem geometric_bound {t : ℝ} (ht : 0 < t) :
    1 / (1 - exp (-t)) ≤ 1 + 1/t := by
  have hp : 0 < 1 - exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have he : (t+1) * exp (-t) ≤ 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul]
    exact add_one_le_exp _
  field_simp
  linarith

/-- Product which is differentiated in the integration-by-parts identity. -/
noncomputable def boundary (k u n : ℕ) (t : ℝ) : ℝ :=
  exp (-((u : ℝ)*t)) * lapK n t * Asym.g k t

/-- Pointwise majorant for the boundary product, controlling both ends. -/
theorem boundary_bounds (k u n : ℕ) {t : ℝ} (ht : 0 < t) :
    0 ≤ boundary k u n t ∧ boundary k u n t ≤
      (monoLap (k+3) u t + monoLap (k+2) u t) / 6 := by
  have hp : 0 < 1 - exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hl := lapK_pos n ht
  unfold boundary Asym.g
  refine ⟨by positivity, ?_⟩
  rw [← mul_one_div (t^k)]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (lapK_upper n ht.le) (exp_pos _).le)
    (mul_le_mul_of_nonneg_left (geometric_bound ht) (pow_nonneg ht.le k))
      (by positivity) (by positivity))
  rw [monoLap, monoLap, pow_add, pow_add]
  apply le_of_eq
  field_simp

/-- A single term decays at infinity. -/
theorem mono_top (k : ℕ) {u : ℕ} (hu : 0 < u) :
    Tendsto (monoLap k u) atTop (𝓝 0) := by
  unfold monoLap
  simpa only [rpow_natCast, neg_mul] using
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) u (by positivity)

/-- Vanishing at the infinite endpoint. -/
theorem boundary_top (k n : ℕ) {u : ℕ} (hu : 0 < u) :
    Tendsto (boundary k u n) atTop (𝓝 0) := by
  have h := ((mono_top (k+3) hu).add (mono_top (k+2) hu)).div_const 6
  rw [zero_add, zero_div] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    ((eventually_gt_atTop 0).mono fun _ ht => (boundary_bounds k u n ht).1)
    ((eventually_gt_atTop 0).mono fun _ ht => (boundary_bounds k u n ht).2)

/-- Right continuity of each elementary majorant at zero. -/
theorem mono_zero {k : ℕ} (hk : 0 < k) (u : ℕ) :
    Tendsto (monoLap k u) (𝓝[>] 0) (𝓝 0) := by
  have he : Continuous (monoLap k u) := by unfold monoLap; fun_prop
  have h := (he.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
  rw [ContinuousWithinAt, show monoLap k u 0 = 0 by simp [monoLap, zero_pow hk.ne']] at h
  exact h

/-- The value at zero is zero with the totalized division convention. -/
theorem boundary_zero (k u n : ℕ) : boundary k u n 0 = 0 := by simp [boundary, Asym.g]

/-- Continuity of the boundary product from the right, including k=1. -/
theorem boundary_cont (k u n : ℕ) :
    ContinuousWithinAt (boundary k u n) (Ici 0) 0 := by
  rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, boundary_zero]
  have h := ((mono_zero (by omega : 0 < k+3) u).add
    (mono_zero (by omega : 0 < k+2) u)).div_const 6
  rw [zero_add, zero_div] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (eventually_mem_nhdsWithin.mono fun _ ht => (boundary_bounds k u n ht).1)
    (eventually_mem_nhdsWithin.mono fun _ ht => (boundary_bounds k u n ht).2)

end OddZeta.Kernel

/-! ## Integration by parts at a general abscissa (§§4–5) -/

namespace OddZeta.Kernel
open MeasureTheory Set Real

/-- The integrand in the second representation of J. -/
noncomputable def flux (k u n : ℕ) (t : ℝ) : ℝ :=
  t^(k-1) * exp (-((u : ℝ)*t)) * lapL n t / (1-exp (-t))

/-- The splitting formula supplies absolute integrability. -/
theorem flux_int {k u : ℕ} (hk : 0 < k) (hu : 0 < u) (n : ℕ) :
    IntegrableOn (flux k u n) (Ioi 0) := by
  have hi : IntegrableOn (fun t => (Z n : ℝ) *
      (monoLap (k+2) u t / (1-exp (-t)))) (Ioi 0) :=
    Integrable.const_mul (tail_integrable (by omega) hu) _
  exact (hi.add (finiteLap_integrable k n hu)).congr_fun
    (fun t ht => (split_integrand k u n hk ht).symm) measurableSet_Ioi

/-- Unnormalized value of this integral. -/
theorem flux_integral {k u : ℕ} (hk : 0 < k) (hu : 0 < u) (n : ℕ) :
    (∫ t in Ioi (0 : ℝ), flux k u n t) = (k+2).factorial * J k u n := by
  have h := (two_integrals k n hk hu).2.1.symm
  rw [input_integral k n hu] at h
  rw [mul_comm]
  exact (div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).mp h

/-- The derivative of the boundary product, with cancellation carried out
only on the open interval of integration. -/
theorem boundary_deriv {k : ℕ} (hk : 0 < k) (u n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (boundary k u n)
      (flux k u n t - ((u : ℝ) + n/2) * boundary k u n t +
       exp (-((u : ℝ)*t)) * lapK n t * deriv (Asym.g k) t) t := by
  have h1 : HasDerivAt (fun x : ℝ => exp (-((u : ℝ)*x)))
      (exp (-((u : ℝ)*t)) * -(u : ℝ)) t := by
    simpa only [mul_one, Pi.neg_apply] using ((hasDerivAt_id' t).const_mul (u : ℝ)).neg.exp
  have h2 : HasDerivAt (lapK n) (deriv (lapK n) t) t :=
    (lapK_deriv n t).differentiableAt.hasDerivAt
  have h3 : HasDerivAt (Asym.g k) (deriv (Asym.g k) t) t :=
    ((Asym.g_smooth k).differentiableOn (by simp)).hasDerivAt (isOpen_Ioi.mem_nhds ht)
  convert (h1.fun_mul h2).fun_mul h3 using 1
  · rfl
  rw [flux, boundary, lapL_eq, Asym.g, show t^k = t^(k-1) * t from
    (by rw [← pow_succ, Nat.sub_add_cancel hk])]
  ring

/-- General integration by parts, with integrability of the two weighted
tests made explicit in order to allow shifts of the starting point. -/
theorem parts {k u : ℕ} (hk : 0 < k) (hu : 0 < u) (n : ℕ)
    (h₀ : IntegrableOn (boundary k u n) (Ioi 0))
    (h₁ : IntegrableOn (fun t => exp (-((u : ℝ)*t)) * lapK n t *
      deriv (Asym.g k) t) (Ioi 0)) :
    (k+2).factorial * J k u n =
      ((u : ℝ)+n/2) * (∫ t in Ioi (0 : ℝ), boundary k u n t) -
      ∫ t in Ioi (0 : ℝ), exp (-((u : ℝ)*t)) * lapK n t * deriv (Asym.g k) t := by
  have h2 := Integrable.const_mul h₀ ((u : ℝ)+n/2)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    (boundary_cont k u n) (f' := fun t =>
      flux k u n t - ((u : ℝ) + n/2) * boundary k u n t +
        exp (-((u : ℝ)*t)) * lapK n t * deriv (Asym.g k) t)
    (fun _ ht => boundary_deriv hk u n ht)
    (((flux_int hk hu n).sub h2).add h₁) (boundary_top k n hu)
  have his : IntegrableOn (fun t => flux k u n t - ((u : ℝ)+n/2) * boundary k u n t)
      (Ioi 0) := (flux_int hk hu n).sub h2
  rw [integral_add his h₁,
    integral_sub (flux_int hk hu n) h2, integral_const_mul,
    boundary_zero, flux_integral hk hu] at h
  linarith

end OddZeta.Kernel

/-! ## The mean identity on the diagonal and each shifted row (§4) -/

namespace OddZeta.Kernel
open Real Set MeasureTheory Asym

/-- Exponential tilt corresponding to shifting the abscissa by e. -/
noncomputable def tilt (e : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  exp (-((e : ℝ)*t)) * f t

/-- The exponential factor is smooth. -/
theorem tilt_smooth {f : ℝ → ℝ} (e : ℕ) (h : ContDiffOn ℝ ⊤ f (Ioi 0)) :
    ContDiffOn ℝ ⊤ (tilt e f) (Ioi 0) := by
  unfold tilt
  exact ContDiffOn.mul (by fun_prop) h

/-- On the positive axis the tilt factor is at most one. -/
theorem tilt_growth {f : ℝ → ℝ} (e : ℕ) (h : Growth f) : Growth (tilt e f) := by
  apply h.mono
  intro x hx
  rw [tilt, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr (by
    have : 0 ≤ (e : ℝ) * x := by positivity
    linarith))

/-- Normalization of both shifted integrals. -/
theorem tilt_formula {n : ℕ} (hn : 0 < n) (e : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    exp (-(((n+e : ℕ) : ℝ)*t)) * lapK n t * f t =
      massF n n * (density n t * tilt e f t) := by
  rw [density, tilt, Nat.cast_add, add_mul, neg_add, exp_add]
  have hz := (massF_pos n hn).ne'
  field_simp

/-- The original two terms for integration by parts are integrable. -/
theorem tilt_integrable {n : ℕ} (hn : 0 < n) (e : ℕ) {f : ℝ → ℝ}
    (hs : ContDiffOn ℝ ⊤ f (Ioi 0)) (hg : Growth f) :
    IntegrableOn (fun t => exp (-(((n+e : ℕ) : ℝ)*t)) * lapK n t * f t) (Ioi 0) := by
  simp_rw [tilt_formula hn e f]
  exact Integrable.const_mul
    (density_moments.test_integrable (tilt_smooth e hs) (tilt_growth e hg) hn) _

/-- The product rule for the test function on the open half-line. -/
theorem tilt_deriv (e k : ℕ) {t : ℝ} (ht : 0 < t) :
    deriv (tilt e (g k)) t =
      tilt e (deriv (g k)) t - (e : ℝ) * tilt e (g k) t := by
  have hd : HasDerivAt (fun x : ℝ => exp (-((e : ℝ)*x)))
      (exp (-((e : ℝ)*t)) * -(e : ℝ)) t := by
    simpa only [mul_one, Pi.neg_apply] using ((hasDerivAt_id' t).const_mul (e : ℝ)).neg.exp
  have hg : HasDerivAt (g k) (deriv (g k) t) t :=
    ((g_smooth k).differentiableOn (by simp)).hasDerivAt (isOpen_Ioi.mem_nhds ht)
  unfold tilt
  rw [(hd.fun_mul hg).deriv]
  ring

/-- Integration of the product-rule identity. -/
theorem tilt_deriv_expect {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (e : ℕ) :
    expect density n (deriv (tilt e (g k))) =
      expect density n (tilt e (deriv (g k))) - (e : ℝ) * expect density n (tilt e (g k)) := by
  have hd := density_moments.test_integrable
    (tilt_smooth e ((g_smooth k).deriv_of_isOpen isOpen_Ioi le_top))
    (tilt_growth e (g_deriv_growth hk)) hn
  have hg := density_moments.test_integrable (tilt_smooth e (g_smooth k))
    (tilt_growth e (g_growth hk)) hn
  unfold expect
  rw [← integral_const_mul, ← integral_sub hd (Integrable.const_mul hg _)]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  simp only [tilt_deriv e k ht]
  ring

/-- The mean identity also holds for every adjacent or further shifted row. -/
theorem tilted_mean {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (e : ℕ) :
    (k+2).factorial * (J k (n+e) n / massF n n) =
      3/2 * n * expect density n (tilt e (g k)) -
        expect density n (deriv (tilt e (g k))) := by
  have h := parts hk (by omega : 0 < n+e) n
    (tilt_integrable hn e (g_smooth k) (g_growth hk))
    (tilt_integrable hn e ((g_smooth k).deriv_of_isOpen isOpen_Ioi le_top) (g_deriv_growth hk))
  unfold boundary at h
  simp_rw [tilt_formula hn, integral_const_mul] at h
  rw [tilt_deriv_expect hk hn]
  unfold expect
  rw [← mul_div_assoc, h, Nat.cast_add]
  have hz := (massF_pos n hn).ne'
  field_simp
  ring

/-- The unshifted mean identity of the paper. -/
theorem mean_identity {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    (k+2).factorial * (J k n n / massF n n) =
      3/2 * n * expect density n (g k) - expect density n (deriv (g k)) := by
  have he : tilt 0 (g k) = g k := by ext t; simp [tilt]
  simpa only [he, Nat.add_zero] using tilted_mean hn hk 0

end OddZeta.Kernel

/-! ## Three-term asymptotic of the actual grid phase (§4) -/

namespace OddZeta.Kernel
open PowerSeries

/-- Factorial formula for the integral mass. -/
theorem massF_formula (n : ℕ) {u : ℕ} (hu : 0 < u) :
    massF n u = ((u : ℝ) * ((u+n).choose n : ℝ))⁻¹ ^ 4 := by
  have h := congrArg (coeff 0) (Den.F_rescale 1 n hu)
  rw [coeff_rescale, pow_zero, one_mul, coeff_C_mul, coeff_zero_eq_constantCoeff,
    Den.band, map_prod] at h
  simp only [map_pow, Den.geom, constantCoeff_mk, pow_zero, one_pow, Finset.prod_const_one,
    mul_one, Den.factor] at h
  unfold massF
  rw [coeff_zero_eq_constantCoeff, h]
  push_cast
  rfl

/-- The signed multiplier is the ratio of the two normalizing factors. -/
theorem grid_equation {n : ℕ} (hn : 0 < n) :
    (Z n : ℝ) / massF n n = (-1 : ℝ)^n * gridSize n := by
  rw [massF_formula _ hn, gridSize_real, Z, ← two_mul, ← Nat.centralBinom_eq_two_mul_choose]
  push_cast
  rw [inv_pow, div_inv_eq_mul]
  ring

/-- The grid phase for any fixed shift in the starting index. -/
noncomputable def gridPhase (k e n : ℕ) : ℝ :=
  (-1 : ℝ)^n * gridSize n * (zetaReal (k+3) - R k (n+e) n)

/-- It is precisely the positive integral divided by the diagonal mass. -/
theorem phase_eq (k e : ℕ) {n : ℕ} (hn : 0 < n) :
    gridPhase k e n = J k (n+e) n / massF n n := by
  rw [gridPhase, ← grid_equation hn, rectangle _ _ (by omega), div_mul_eq_mul_div]

/-- No assumption about transcendence, periods or asymptotic independence
is used for the three-term expansion. -/
theorem phase_expansion {k : ℕ} (hk : 0 < k) :
    Asym.Err 2 (fun n => gridPhase k 0 n -
      (Asym.kappa k * n + Asym.lambda k + Asym.rho k / n)) := by
  apply density_moments.asymptotic hk
  intro n hn
  rw [phase_eq _ _ hn, Nat.add_zero]
  exact mean_identity hn hk

end OddZeta.Kernel

#lint+ docBlameThm
