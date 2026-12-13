module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
public import OddZeta.BettiRows
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.RingTheory.Etale.Kaehler

/-! # OddZeta.CurvePeriods · v0.2.0 -/

@[expose] public section

/-! ## Bernoulli endpoint cancellation in §9

Use the normalized coordinate w/T. The integration by parts and the
iterated-integral interpretation are proved below and in the applications.
-/

namespace OddZeta
open Polynomial Finset
noncomputable section

/-- Bernoulli polynomial divided by its factorial. -/
def normalizedBernoulli (n : ℕ) : ℚ[X] :=
  C ((n.factorial : ℚ)⁻¹) * Polynomial.bernoulli n

/-- The normalized polynomials form an Appell sequence without multipliers. -/
theorem derivative_normalized (n : ℕ) :
    derivative (normalizedBernoulli (n + 1)) = normalizedBernoulli n := by
  unfold normalizedBernoulli
  rw [derivative_C_mul, Polynomial.derivative_bernoulli, Nat.add_sub_cancel,
    ← mul_assoc, ← map_natCast (C : ℚ →+* ℚ[X]), ← map_mul, Nat.factorial_succ,
    Nat.cast_mul, mul_comm ((n + 1 : ℕ) : ℚ), mul_inv_rev]
  have hn : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [mul_right_comm, inv_mul_cancel₀ hn, one_mul]

/-- All derivatives up to the original degree, including the last constant. -/
theorem derivative_iterate_normalized (j n : ℕ) (hj : j ≤ n) :
    derivative^[j] (normalizedBernoulli n) = normalizedBernoulli (n - j) := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Function.iterate_succ_apply, derivative_normalized, ih n (by omega)]
      simp

/-- Endpoint difference of the normalized j-th derivative in the scaled variable. -/
def jump (n j : ℕ) : ℚ :=
  let p := derivative^[j] (normalizedBernoulli n)
  p.eval 1 - p.eval 0

/-- Precisely one derivative contributes for every positive order. -/
theorem jump_eq (n j : ℕ) (hn : 0 < n) (hj : j ≤ n) :
    jump n j = if j = n - 1 then 1 else 0 := by
  unfold jump
  rw [derivative_iterate_normalized _ _ hj]
  simp only [normalizedBernoulli, eval_mul, eval_C, bernoulli_eval_one, bernoulli_eval_zero]
  split
  · rw [show n - j = 1 by omega]
    norm_num [bernoulli'_one, _root_.bernoulli_one]
  · rw [bernoulli_eq_bernoulli'_of_ne_one (show n - j ≠ 1 by omega), sub_self]

/-- Algebraic right hand side of the integration by parts formula, in any
characteristic zero field, with arbitrary values for the polylogarithms. -/
theorem boundary_sum {K : Type} [Field K] [CharZero K] (T : K) (L : ℕ → K)
    (n : ℕ) (hn : 0 < n) :
    (∑ j ∈ range (n + 1), (-1 : K) ^ j * (T ^ (n - j) * (jump n j : K)) * L (j + 1)) =
      (-1 : K) ^ (n - 1) * T * L n := by
  rw [sum_eq_single (n - 1)]
  · rw [jump_eq n _ hn (by omega), show n - (n - 1) = 1 by omega,
      Nat.sub_add_cancel hn]
    simp
  · intro j hj hne
    rw [mem_range] at hj
    simp [jump_eq n j hn (by omega), hne]
  · simp [mem_range]

end
end OddZeta

/-! ## The path, its pullbacks and the Bernoulli weight (§9) -/

noncomputable section

namespace OddZeta.Curve

open Polynomial

/-- A logarithm along a path winding once about zero. -/
def w (t : ℝ) : ℂ := -4 * (t : ℂ) * (1 - (t : ℂ)) + tau * (t : ℂ)

/-- The derivative of the logarithm along the path. -/
def dw (t : ℝ) : ℂ := -4 + 8 * (t : ℂ) + tau

/-- The closed path based at the ordinary point -1. -/
def z (t : ℝ) : ℂ := -Complex.exp (w t)

/-- Pullback of dz/(1-z), in the parameter t. -/
def formA (t : ℝ) : ℂ := z t * dw t / (1 - z t)

/-- The scaled, factorial-normalized Bernoulli weight. -/
def weight (s : ℕ) (t : ℝ) : ℂ :=
  tau ^ s * aeval (w t / tau) (normalizedBernoulli s)

/-- The initial logarithm. -/
@[simp] theorem w_zero : w 0 = 0 := by simp [w]

/-- The terminal logarithm. -/
@[simp] theorem w_one : w 1 = tau := by simp [w]

/-- The initial point of the loop. -/
@[simp] theorem z_zero : z 0 = -1 := by simp [z]

/-- The terminal point of the loop. -/
@[simp] theorem z_one : z 1 = -1 := by simp [z, tau, Complex.exp_two_pi_mul_I]

/-- The loop never meets the puncture at zero. -/
theorem z_ne_zero (t : ℝ) : z t ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)

/-- The modulus is an explicit real exponential. -/
theorem norm_z (t : ℝ) : ‖z t‖ = Real.exp (-4 * t * (1 - t)) := by
  rw [z, norm_neg, Complex.norm_exp]
  simp [w, tau, Complex.mul_re, Complex.mul_im]

/-- Strict decay holds on the interior, as required for geometric summation. -/
theorem norm_z_lt_one {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : ‖z t‖ < 1 := by
  rw [norm_z, Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) ht.1) (sub_pos.mpr ht.2)

/-- The puncture at one is avoided even by the extension to all real parameters. -/
theorem z_ne_one (t : ℝ) : z t ≠ 1 := by
  intro h
  have hm := norm_z t
  rw [h, norm_one, eq_comm, Real.exp_eq_one_iff] at hm
  rcases mul_eq_zero.mp hm with h0 | h1
  · have ht := (mul_eq_zero.mp h0).resolve_left (by norm_num)
    rw [ht, z_zero] at h
    norm_num at h
  · rw [← sub_eq_zero.mp h1, z_one] at h
    norm_num at h

/-- The derivative of the polynomial logarithm along the path. -/
theorem w_hasDeriv (t : ℝ) : HasDerivAt w (dw t) t := by
  have ht : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  convert ((ht.const_mul (-4)).mul (ht.const_sub 1)).add (ht.const_mul tau) using 1
  · rfl
  · unfold dw
    ring

/-- The pullback of dz equals z dw. -/
theorem z_hasDeriv (t : ℝ) : HasDerivAt z (z t * dw t) t := by
  rw [show z t = -Complex.exp (w t) from rfl, neg_mul]
  exact (w_hasDeriv t).cexp.neg

/-- Smoothness of the path over the real parameter. -/
theorem z_smooth : ContDiff ℝ 1 z := by
  have hc : ContDiff ℝ 1 (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  unfold z w
  fun_prop

/-- The path and its differential data are continuous. -/
theorem z_cont : Continuous z := z_smooth.continuous

/-- Continuity of the logarithmic differential. -/
theorem dw_cont : Continuous dw := by unfold dw; fun_prop

/-- Continuity of the other pullback, including both endpoints. -/
theorem formA_cont : Continuous formA :=
  (z_cont.mul dw_cont).div (continuous_const.sub z_cont)
    (fun t => sub_ne_zero.mpr (z_ne_one t).symm)

/-- Continuity of the scaled Bernoulli polynomial along the path. -/
theorem weight_cont (s : ℕ) : Continuous (weight s) := by
  have hw : Continuous w := continuous_iff_continuousAt.mpr fun t => (w_hasDeriv t).continuousAt
  have hp : Continuous (fun x : ℂ => aeval x (normalizedBernoulli s)) :=
    continuous_iff_continuousAt.mpr fun x =>
      ((normalizedBernoulli s).hasDerivAt_aeval x).continuousAt
  exact continuous_const.mul (hp.comp (hw.div_const tau))

/-- The degree-zero member has value one. -/
@[simp] theorem weight_zero (t : ℝ) : weight 0 t = 1 := by
  simp [weight, normalizedBernoulli, Polynomial.bernoulli_zero]

/-- Differentiation decreases the weight by one with no numerical multiplier. -/
theorem weight_hasDeriv (s : ℕ) (t : ℝ) :
    HasDerivAt (weight (s+1)) (weight s t * dw t) t := by
  have h := ((normalizedBernoulli (s+1)).hasDerivAt_aeval (w t / tau)).comp t
    ((w_hasDeriv t).div_const tau)
  rw [derivative_normalized] at h
  convert h.const_mul (tau ^ (s+1)) using 1
  · rfl
  · rw [weight, pow_succ]
    field_simp [tau_ne]

/-- The endpoint difference contributes only at degree one. -/
theorem weight_jump (s : ℕ) :
    weight (s+1) 1 - weight (s+1) 0 = if s = 0 then tau else 0 := by
  have hj := jump_eq (s+1) 0 (Nat.succ_pos _ ) (Nat.zero_le _)
  simp only [jump, Function.iterate_zero, id_eq, Nat.add_sub_cancel, eq_comm (a := 0)] at hj
  have he (p : ℚ[X]) (x : ℚ) : aeval (x : ℂ) p = ((p.eval x : ℚ) : ℂ) := by
    exact (eval₂_at_apply (p := p) (algebraMap ℚ ℂ) x)
  rw [weight, weight, w_one, w_zero, div_self tau_ne, zero_div, ← mul_sub]
  have h1 : aeval (1 : ℂ) (normalizedBernoulli (s+1)) =
      (((normalizedBernoulli (s+1)).eval 1 : ℚ) : ℂ) := by simpa using he (normalizedBernoulli (s+1)) 1
  have h0 : aeval (0 : ℂ) (normalizedBernoulli (s+1)) =
      (((normalizedBernoulli (s+1)).eval 0 : ℚ) : ℂ) := by simpa using he (normalizedBernoulli (s+1)) 0
  rw [h1, h0, ← Rat.cast_sub, hj]
  split_ifs with h
  · subst s
    simp
  · simp

end OddZeta.Curve
end

/-! ## Termwise integration on the ordinary closed loop (§9) -/

noncomputable section
namespace OddZeta.Curve

open MeasureTheory

/-- Geometric summand of the weighted integral. -/
def phase (s m : ℕ) (t : ℝ) : ℂ := weight s t * z t ^ m * dw t

/-- The integral of a single Fourier mode. -/
def mode (s m : ℕ) : ℂ := ∫ t in (0 : ℝ)..1, phase s m t

/-- Every individual mode is continuous on the whole parameter axis. -/
theorem phase_cont (s m : ℕ) : Continuous (phase s m) :=
  ((weight_cont s).mul (z_cont.pow m)).mul dw_cont

/-- Derivative of a geometric mode, for every strictly positive order. -/
theorem z_pow_hasDeriv (m : ℕ) (hm : 0 < m) (t : ℝ) :
    HasDerivAt (fun u => z u ^ m) ((m : ℂ) * z t ^ m * dw t) t := by
  convert (z_hasDeriv t).fun_pow m using 1
  rw [← mul_assoc, mul_assoc (m : ℂ) (z t ^ (m-1)), ← pow_succ, Nat.sub_add_cancel hm]

/-- The first mode integral vanishes because the endpoints coincide. -/
theorem mode_zero (m : ℕ) (hm : 0 < m) : mode 0 m = 0 := by
  have hd (t : ℝ) : HasDerivAt (fun u => z u ^ m) ((m : ℂ) * phase 0 m t) t := by
    rw [phase, weight_zero, one_mul, ← mul_assoc]
    exact z_pow_hasDeriv m hm t
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun t => (m : ℂ) * phase 0 m t) (fun t _ => hd t)
    ((continuous_const.mul (phase_cont 0 m)).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul, z_one, z_zero, sub_self] at he
  exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

/-- Integration by parts in one step, with both ordinary boundary values. -/
theorem mode_step (s m : ℕ) (hm : 0 < m) :
    mode s m + (m : ℂ) * mode (s+1) m =
      (if s = 0 then tau else 0) * (-1)^m := by
  have hd (t : ℝ) : HasDerivAt (fun u => weight (s+1) u * z u ^ m)
      (phase s m t + (m : ℂ) * phase (s+1) m t) t := by
    convert (weight_hasDeriv s t).fun_mul (z_pow_hasDeriv m hm t) using 1
    unfold phase
    ring
  have hp := (phase_cont s m).intervalIntegrable 0 1 (μ := volume)
  have hq : IntervalIntegrable (fun t => (m : ℂ) * phase (s+1) m t) volume 0 1 :=
    (continuous_const.mul (phase_cont (s+1) m)).intervalIntegrable _ _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun t => phase s m t + (m : ℂ) * phase (s+1) m t)
    (fun t _ => hd t) (hp.add hq)
  rw [intervalIntegral.integral_add hp hq, intervalIntegral.integral_const_mul,
    z_one, z_zero, ← sub_mul, weight_jump] at he
  exact he

/-- The closed form for every positive power of the geometric expansion. -/
theorem mode_eval (s m : ℕ) (hm : 0 < m) :
    mode (s+1) m = (-1 : ℂ)^s * tau * ((-1)^m / (m : ℂ)^(s+1)) := by
  have hn : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  induction s with
  | zero =>
    have h := mode_step 0 m hm
    rw [mode_zero m hm, zero_add, ite_eq_left rfl] at h
    apply mul_left_cancel₀ hn
    rw [h, pow_zero, one_mul, zero_add, pow_one]
    field_simp
  | succ s ih =>
    have h := mode_step (s+1) m hm
    rw [ite_eq_right (Nat.succ_ne_zero _), zero_mul, ih] at h
    apply mul_left_cancel₀ hn
    rw [eq_neg_of_add_eq_zero_right h, pow_succ (-1 : ℂ) s, pow_succ (m : ℂ) (s+1)]
    field_simp

end OddZeta.Curve
end

/-! ## Geometric summation on the loop without analytic continuation (§9) -/

noncomputable section
namespace OddZeta.Curve

open MeasureTheory Finset Filter Topology

/-- The integral in the loop formula, prior to division by the periods. -/
def integral (s : ℕ) : ℂ := ∫ t in (0 : ℝ)..1, weight s t * formA t

/-- Remainder after geometric summation through the Nth power of z. -/
def residual (s N : ℕ) (t : ℝ) : ℂ := weight s t * formA t * z t ^ N

/-- Exact geometric splitting, valid even at the ordinary endpoints. -/
theorem sum_phase (s N : ℕ) (t : ℝ) :
    ∑ j ∈ range N, phase s (j+1) t = weight s t * formA t - residual s N t := by
  have h : (∑ j ∈ range N, z t ^ j) = (1 - z t ^ N) / (1 - z t) :=
    (eq_div_iff (sub_ne_zero.mpr (z_ne_one t).symm)).mpr (geom_sum_mul_neg _ _)
  simp only [phase, pow_succ, ← sum_mul, ← mul_sum, h, residual, formA]
  ring

/-- The geometric error is continuous for every truncation order. -/
theorem residual_cont (s N : ℕ) : Continuous (residual s N) :=
  ((weight_cont s).mul formA_cont).mul (z_cont.pow N)

/-- Integrated remainder tends to zero. The proof discards the two endpoints
as a null set and uses a single continuous majorant on the compact interval. -/
theorem residual_limit (s : ℕ) :
    Tendsto (fun N => ∫ t in (0 : ℝ)..1, residual s N t) atTop (𝓝 0) := by
  have hb : IntegrableOn (fun t => ‖weight s t * formA t‖) (Set.Ioo 0 1) :=
    ((weight_cont s).mul formA_cont).norm.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hb' (N : ℕ) : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 1),
      ‖residual s N t‖ ≤ ‖weight s t * formA t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [residual, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (norm_z_lt_one ht).le)
  have hl : ∀ᵐ t ∂volume.restrict (Set.Ioo 0 1),
      Tendsto (fun N => residual s N t) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simpa only [residual, mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_z_lt_one ht)).const_mul
        (weight s t * formA t)
  have he := tendsto_integral_of_dominated_convergence
    (F := residual s) (f := fun _ => 0) (fun t => ‖weight s t * formA t‖)
    (fun N => (residual_cont s N).aestronglyMeasurable) hb hb' hl
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  simpa using he

/-- The integral is the limit of the sums of the individual mode integrals. -/
theorem mode_limit (s : ℕ) :
    Tendsto (fun N => ∑ j ∈ range N, mode s (j+1)) atTop (𝓝 (integral s)) := by
  have e (N : ℕ) : (∑ j ∈ range N, mode s (j+1)) =
      integral s - ∫ t in (0 : ℝ)..1, residual s N t := by
    rw [integral, ← intervalIntegral.integral_sub (f := fun t => weight s t * formA t)
      (((weight_cont s).mul formA_cont).intervalIntegrable _ _)
      ((residual_cont s N).intervalIntegrable _ _)]
    simp_rw [← sum_phase]
    exact (intervalIntegral.integral_finsetSum (f := fun j => phase s (j+1))
      (fun j _ => (phase_cont _ _).intervalIntegrable _ _)).symm
  simp_rw [e]
  simpa using (residual_limit s).const_sub (integral s)

/-- Rational factor in the alternating zeta identity at positive integral weight. -/
def factor (s : ℕ) : ℚ := 1 - 2 * (1 / 2 : ℚ)^s

/-- The coefficient to be divided out is nonzero at every order at least two. -/
theorem factor_pos {s : ℕ} (hs : 1 < s) : 0 < factor s := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have h : (1/2 : ℚ)^n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  unfold factor
  rw [pow_succ, show 2 * ((1/2 : ℚ)^n * (1/2)) = (1/2 : ℚ)^n by ring]
  exact sub_pos.mpr h

/-- Alternating sum, with exponent m = j + 1 and sign beginning at -1. -/
theorem alternating {s : ℕ} (hs : 1 < s) :
    HasSum (fun j : ℕ => (-1 : ℂ)^(j+1) / ((j+1 : ℕ) : ℂ)^s)
      (-(factor s : ℂ) * (zetaReal s : ℂ)) := by
  let f := fun j : ℕ => 1 / ((j+1 : ℕ) : ℂ)^s
  have hf : HasSum f (zetaReal s : ℂ) := by
    simpa [f, zetaReal] using (zetaReal_summable hs).hasSum.mapL Complex.ofRealCLM
  have ho : HasSum (fun j => f (2*j+1)) ((1/2 : ℂ)^s * (zetaReal s : ℂ)) := by
    convert hf.mul_left ((1/2 : ℂ)^s) using 1
    funext j
    unfold f
    rw [show 2*j+1+1 = 2*(j+1) by omega]
    simp [mul_pow]
    exact mul_comm _ _
  have he := (hf.summable.comp_injective (i := fun k => 2*k)
    (by intro i j h; dsimp at h; omega)).hasSum
  have hsum := (HasSum.even_add_odd (f := f) he ho).unique hf
  let g := fun j : ℕ => (-1 : ℂ)^(j+1) / ((j+1 : ℕ) : ℂ)^s
  have ge : HasSum (fun j => g (2*j)) (-(∑' j, f (2*j))) := by
    simpa [g, f, pow_succ (-1 : ℂ) (2*_), pow_mul, neg_div] using he.neg
  have go : HasSum (fun j => g (2*j+1)) ((1/2 : ℂ)^s * (zetaReal s : ℂ)) := by
    convert ho using 1
    funext j
    simp only [g, f, show 2*j+1+1 = 2*(j+1) by omega, pow_mul]
    norm_num
  convert HasSum.even_add_odd (f := g) ge go using 1
  unfold factor
  push_cast
  change (∑' j, f (2*j)) + _ = _ at hsum
  rw [eq_sub_of_add_eq hsum]
  ring

/-- The weighted integral evaluates at the alternating zeta value. -/
theorem integral_eval {s : ℕ} (hs : 1 < s) :
    integral s = (-1 : ℂ)^s * tau * (factor s : ℂ) * (zetaReal s : ℂ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  have he : HasSum (fun j : ℕ => mode (n+1) (j+1))
      ((-1 : ℂ)^n * tau * (-(factor (n+1) : ℂ) * (zetaReal (n+1) : ℂ))) := by
    convert (alternating hs).mul_left ((-1 : ℂ)^n * tau) using 1
    funext j
    exact mode_eval _ _ (Nat.succ_pos j)
  rw [tendsto_nhds_unique (mode_limit _) he.tendsto_sum_nat, pow_succ]
  ring

/-- The ordinary-loop formula for the analytic Riemann zeta function. -/
theorem loop_formula {s : ℕ} (hs : 1 < s) :
    riemannZeta s = (-1 : ℂ)^s / ((factor s : ℂ) * tau) * integral s := by
  rw [← zetaReal_eq hs, integral_eval hs]
  have h : (factor s : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr (factor_pos hs).ne'
  field_simp [tau_ne]
  rw [← pow_mul, mul_comm s 2, pow_mul]
  norm_num

end OddZeta.Curve
end

/-! ## The curve-period field used for the conditional approximation statements

Local definitions following OpenAI, math, revision
0a7d702ba75db81ba09de7600adeefcd637588c1,
lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean,
lines 13–32. The expressions defining both the iterated integral and the
field are kept in the same order as in that source. The base field here
is the abbreviation AlgNumbers for algebraicClosure ℚ ℂ. There is no
import of an approximation theorem.
-/

noncomputable section
namespace OddZeta.Curve
open KaehlerDifferential

/-- The head of the list gives the outermost integration. -/
def iteratedIntegral {A : Type} (c : ℝ → A → ℂ) : List (List (A × A)) → ℝ → ℂ
  | [], _ => 1
  | ω :: l, t => ∫ s in (0 : ℝ)..t,
      (ω.map fun p => c s p.1 * deriv (fun u => c u p.2) s).sum * iteratedIntegral c l s

/-- The specified intermediate field of complex curve periods. -/
def curvePeriodField : IntermediateField AlgNumbers ℂ :=
  IntermediateField.adjoin AlgNumbers {z | ∃ (A : Type) (_ : CommRing A) (_ : Algebra AlgNumbers A)
    (_ : Algebra.Smooth AlgNumbers A) (c : ℝ → A →ₐ[AlgNumbers] ℂ),
    Module.rankAtStalk (R := A) Ω[A⁄AlgNumbers] = 1 ∧
    (∀ f, ContinuousOn (fun s => c s f) (Set.Icc 0 1)) ∧
    (∃ (n : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t n = 1 ∧
      ∀ i, i < n → t i < t (i + 1) ∧
        ∀ f, ContDiffOn ℝ 1 (fun s => c s f) (Set.Icc (t i) (t (i + 1)))) ∧
    (∀ f, c 0 f ∈ AlgNumbers) ∧ (∀ f, c 1 f ∈ AlgNumbers) ∧
    ∃ l, z = iteratedIntegral (fun s => c s) l 1}

/-- A globally C¹ path with these endpoints uses the trivial one-piece partition. -/
theorem mem_of_smooth {A : Type} [CommRing A] [Algebra AlgNumbers A]
    [Algebra.Smooth AlgNumbers A] (c : ℝ → A →ₐ[AlgNumbers] ℂ)
    (rank : Module.rankAtStalk (R := A) Ω[A⁄AlgNumbers] = 1)
    (smooth : ∀ f, ContDiff ℝ 1 (fun s => c s f))
    (left : ∀ f, c 0 f ∈ AlgNumbers) (right : ∀ f, c 1 f ∈ AlgNumbers)
    (l : List (List (A × A))) :
    iteratedIntegral (fun s => c s) l 1 ∈ curvePeriodField := by
  apply IntermediateField.subset_adjoin
  refine ⟨A, inferInstance, inferInstance, inferInstance, c, rank,
    fun f => (smooth f).continuous.continuousOn, ?_, left, right, l, rfl⟩
  refine ⟨1, fun i => i, Nat.cast_zero, Nat.cast_one, ?_⟩
  intro i _
  exact ⟨Nat.cast_lt.mpr (Nat.lt_succ_self _), fun f => (smooth f).contDiffOn⟩

end OddZeta.Curve
end

/-! ## The affine line with zero and one deleted (§9) -/

noncomputable section
namespace OddZeta.Curve

open Polynomial KaehlerDifferential

/-- Removing the zeros of this polynomial gives the punctured affine line. -/
def punctures : (AlgNumbers)[X] := X * (1-X)

/-- Its coordinate ring over the algebraic numbers. -/
abbrev Coord := Localization.Away punctures

/-- The affine curve is smooth by composition with a principal open immersion. -/
theorem coord_smooth : Algebra.Smooth AlgNumbers Coord := by
  let : Algebra.Smooth AlgNumbers (AlgNumbers)[X] := {}
  let : Algebra.Smooth (AlgNumbers)[X] Coord := Algebra.Smooth.of_isLocalization_Away punctures
  exact Algebra.Smooth.comp AlgNumbers (AlgNumbers)[X] Coord

/-- A path in the twice-punctured affine line, with algebraic endpoints. -/
structure Trace where
  /-- Complex coordinate along the path. -/
  point : ℝ → ℂ
  /-- No value at the first puncture. -/
  ne_zero : ∀ t, point t ≠ 0
  /-- No value at the second puncture. -/
  ne_one : ∀ t, point t ≠ 1
  /-- Smoothness on the real parameter line, stronger than required. -/
  smooth : ContDiff ℝ 1 point
  /-- The starting point is algebraic. -/
  left : point 0 ∈ AlgNumbers
  /-- The terminal point is algebraic. -/
  right : point 1 ∈ AlgNumbers

namespace Trace

variable (γ : Trace)

/-- Nonvanishing of the polynomial inverted in the coordinate ring. -/
theorem punctures_ne (t : ℝ) : aeval (γ.point t) punctures ≠ 0 := by
  rw [punctures, map_mul, map_sub, map_one, aeval_X]
  exact mul_ne_zero (γ.ne_zero t) (sub_ne_zero.mpr (γ.ne_one t).symm)

/-- Evaluation extends to a genuine algebra homomorphism on the open curve. -/
def ev (t : ℝ) : Coord →ₐ[AlgNumbers] ℂ :=
  IsLocalization.Away.liftAlgHom punctures (f := aeval (γ.point t))
    (isUnit_iff_ne_zero.mpr (γ.punctures_ne t))

/-- Its value on the image of a polynomial is ordinary evaluation. -/
theorem ev_poly (t : ℝ) (p : (AlgNumbers)[X]) :
    γ.ev t (algebraMap (AlgNumbers)[X] Coord p) = aeval (γ.point t) p := by
  rw [ev, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

/-- Every regular function is a fraction with a uniform denominator. -/
theorem ev_fraction (a : Coord) :
    ∃ (n : ℕ) (p : (AlgNumbers)[X]), ∀ t, γ.ev t a =
      aeval (γ.point t) p / (aeval (γ.point t) punctures)^n := by
  obtain ⟨n,p,hp⟩ := IsLocalization.Away.surj punctures a
  refine ⟨n,p,fun t => (eq_div_iff (pow_ne_zero _ (γ.punctures_ne t))).mpr ?_⟩
  rw [← γ.ev_poly, ← γ.ev_poly, ← map_pow, ← map_mul, hp]

/-- Evaluation of a polynomial is smooth along the path. -/
theorem poly_smooth (p : (AlgNumbers)[X]) :
    ContDiff ℝ 1 (fun t => aeval (γ.point t) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | monomial n a =>
    simp only [aeval_monomial]
    exact contDiff_const.mul (γ.smooth.pow n)

/-- Smoothness for all regular functions, including those with poles off the curve. -/
theorem ev_smooth (a : Coord) : ContDiff ℝ 1 (fun t => γ.ev t a) := by
  obtain ⟨n,p,hp⟩ := γ.ev_fraction a
  simp only [hp, div_eq_mul_inv]
  exact (γ.poly_smooth p).mul (((γ.poly_smooth punctures).pow n).inv
    (fun t => pow_ne_zero _ (γ.punctures_ne t)))

/-- Algebraic point coordinates give algebraic values of all regular functions. -/
theorem ev_alg {t : ℝ} (ht : γ.point t ∈ AlgNumbers) (a : Coord) :
    γ.ev t a ∈ AlgNumbers := by
  have h (p : (AlgNumbers)[X]) : aeval (γ.point t) p ∈ AlgNumbers := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      exact AlgNumbers.add_mem hp hq
    | monomial n a =>
      rw [aeval_monomial]
      exact AlgNumbers.mul_mem a.property (pow_mem ht n)
  obtain ⟨n,p,hp⟩ := γ.ev_fraction a
  rw [hp]
  exact AlgNumbers.div_mem (h p) (pow_mem (h punctures) n)

end Trace

/-- The regular coordinate function. -/
def coordX : Coord := algebraMap (AlgNumbers)[X] Coord X

/-- The inverse of the removed polynomial. -/
def invPunctures : Coord := IsLocalization.Away.invSelf punctures

/-- The form dz/z, given as one pair f dg. -/
def B : List (Coord × Coord) := [((1-coordX)*invPunctures, coordX)]

/-- The form dz/(1-z), likewise given as one pair f dg. -/
def A : List (Coord × Coord) := [(coordX*invPunctures, coordX)]

namespace Trace
variable (γ : Trace)

/-- Evaluation of the regular coordinate. -/
theorem coord_eval (t : ℝ) : γ.ev t coordX = γ.point t := by
  rw [coordX, γ.ev_poly, aeval_X]

/-- Evaluation of the inverse of the removed polynomial. -/
theorem inv_eval (t : ℝ) :
    γ.ev t invPunctures = (γ.point t * (1 - γ.point t))⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  have h : algebraMap (AlgNumbers)[X] Coord punctures * invPunctures = 1 :=
    IsLocalization.Away.mul_invSelf _
  have e := congrArg (γ.ev t) h
  rw [map_mul, γ.ev_poly, map_one] at e
  simpa [punctures] using e

/-- Pulling back a single form uses the derivative of its second coordinate. -/
def pull (ω : List (Coord × Coord)) (t : ℝ) : ℂ :=
  (ω.map fun p => γ.ev t p.1 * deriv (fun u => γ.ev u p.2) t).sum

/-- Evaluation of the first differential. -/
theorem pull_B (t : ℝ) : γ.pull B t = deriv γ.point t / γ.point t := by
  simp only [pull, B, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, map_mul, map_sub, map_one, γ.coord_eval, γ.inv_eval]
  have h := sub_ne_zero.mpr (γ.ne_one t).symm
  field_simp [γ.ne_zero t]

/-- Evaluation of the second differential. -/
theorem pull_A (t : ℝ) : γ.pull A t = deriv γ.point t / (1-γ.point t) := by
  simp only [pull, A, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, map_mul, γ.coord_eval, γ.inv_eval]
  field_simp [γ.ne_zero t]

/-- Iteration in the convention of the curve-period field. -/
def word (l : List (List (Coord × Coord))) : ℝ → ℂ :=
  iteratedIntegral (fun s => γ.ev s) l

/-- The empty iterated integral has value one. -/
@[simp] theorem word_nil (t : ℝ) : γ.word [] t = 1 := rfl

/-- The head of the list is integrated last in chronological order. -/
theorem word_cons (ω : List (Coord × Coord)) (l : List (List (Coord × Coord))) (t : ℝ) :
    γ.word (ω :: l) t = ∫ s in (0 : ℝ)..t, γ.pull ω s * γ.word l s := rfl

end Trace

end OddZeta.Curve
end

/-! ## Exact words on the twice-punctured affine line (§9) -/

noncomputable section
namespace OddZeta.Curve

open Polynomial MeasureTheory Finset

/-- The polynomial loop as an admissible trace. -/
def loop : Trace where
  point := z
  ne_zero := z_ne_zero
  ne_one := z_ne_one
  smooth := z_smooth
  left := by rw [z_zero]; exact AlgNumbers.neg_mem AlgNumbers.one_mem
  right := by rw [z_one]; exact AlgNumbers.neg_mem AlgNumbers.one_mem

/-- Along the loop the logarithmic derivative is the derivative of w. -/
theorem loop_B (t : ℝ) : loop.pull B t = dw t := by
  rw [Trace.pull_B]
  change deriv z t / z t = _
  rw [(z_hasDeriv t).deriv, mul_div_cancel_left₀ _ (z_ne_zero _)]

/-- Along the loop the second regular form gives the specified integrand. -/
theorem loop_A (t : ℝ) : loop.pull A t = formA t := by
  rw [Trace.pull_A]
  change deriv z t / (1-z t) = _
  rw [(z_hasDeriv t).deriv, formA]

/-- Each repeated word of logarithmic forms is a divided power of w. -/
theorem repeated_B (j : ℕ) (t : ℝ) :
    loop.word (List.replicate j B) t = w t ^ j / (j.factorial : ℂ) := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ, Trace.word_cons]
    simp_rw [loop_B, ih]
    have hder (u : ℝ) : HasDerivAt
        (fun v => w v ^ (j+1) / ((j+1).factorial : ℂ))
        (dw u * (w u ^ j / (j.factorial : ℂ))) u := by
      convert ((w_hasDeriv u).fun_pow (j+1)).div_const ((j+1).factorial : ℂ) using 1
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
      have hn : ((j+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      field_simp
    have hc : Continuous w := continuous_iff_continuousAt.mpr fun u =>
      (w_hasDeriv u).continuousAt
    have hi : IntervalIntegrable (fun u => dw u * (w u ^ j / (j.factorial : ℂ))) volume 0 t :=
      (dw_cont.mul ((hc.pow j).div_const _)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hder u) hi, w_zero,
      zero_pow (Nat.succ_ne_zero _), zero_div, sub_zero]

/-- The Tate period is a length-one word on the same ordinary loop. -/
theorem tau_word : tau = loop.word [B] 1 := by
  simpa using (repeated_B 1 1).symm

/-- Divided monomials followed chronologically by A. -/
theorem monomial_word (j : ℕ) :
    (∫ t in (0 : ℝ)..1, w t ^ j * formA t) =
      (j.factorial : ℂ) * loop.word (A :: List.replicate j B) 1 := by
  rw [Trace.word_cons, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [loop_A, repeated_B]
  have h : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp

/-- Coefficient of a monomial in the Bernoulli weight, before replacing
the monomial by its iterated integral. -/
def scalar (s j : ℕ) : ℂ :=
  tau ^ s * ((normalizedBernoulli s).coeff j : ℂ) / tau ^ j

/-- Pointwise expansion of the weight in powers of the path logarithm. -/
theorem weight_sum (s : ℕ) (t : ℝ) :
    weight s t * formA t =
      ∑ j ∈ (normalizedBernoulli s).support, scalar s j * (w t ^ j * formA t) := by
  conv_lhs => rw [weight, (normalizedBernoulli s).as_sum_support_C_mul_X_pow, map_sum, mul_sum, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [map_mul, map_pow, aeval_C, aeval_X, div_pow, scalar]
  change tau ^ s * (((normalizedBernoulli s).coeff j : ℂ) * _) * _ = _
  ring

/-- Original integral as a finite linear combination of concrete words. -/
theorem integral_words (s : ℕ) :
    integral s = ∑ j ∈ (normalizedBernoulli s).support,
      scalar s j * ((j.factorial : ℂ) * loop.word (A :: List.replicate j B) 1) := by
  unfold integral
  simp_rw [weight_sum]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro j _
    rw [intervalIntegral.integral_const_mul, monomial_word]
  · intro j _
    have hc : Continuous w := continuous_iff_continuousAt.mpr fun u =>
      (w_hasDeriv u).continuousAt
    exact (continuous_const.mul ((hc.pow j).mul formA_cont)).intervalIntegrable _ _

end OddZeta.Curve
end

/-! ## Real logarithms from paths along the negative half-axis (§9) -/

noncomputable section
namespace OddZeta.Curve

/-- A path from -1 to -x, remaining on the negative real half-axis. -/
def logPath (x t : ℝ) : ℂ := -Complex.exp ((t : ℂ) * (Real.log x : ℂ))

/-- The path avoids zero even away from the segment of integration. -/
theorem logPath_ne_zero (x t : ℝ) : logPath x t ≠ 0 :=
  neg_ne_zero.mpr (Complex.exp_ne_zero _)

/-- The path never meets the other puncture. -/
theorem logPath_ne_one (x t : ℝ) : logPath x t ≠ 1 := by
  rw [logPath, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_neg,
    ← Complex.ofReal_one]
  exact fun h => (lt_trans (neg_lt_zero.mpr (Real.exp_pos _)) zero_lt_one).ne
    (Complex.ofReal_injective h)

/-- This exponential parametrization has constant logarithmic derivative. -/
theorem logPath_hasDeriv (x t : ℝ) :
    HasDerivAt (logPath x) (logPath x t * (Real.log x : ℂ)) t := by
  have ht : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp
  have hh := (ht.mul_const (Real.log x : ℂ)).cexp.neg
  rw [one_mul] at hh
  rw [show logPath x t = -Complex.exp ((t : ℂ) * (Real.log x : ℂ)) from rfl, neg_mul]
  exact hh

/-- Algebraic positive x gives algebraic endpoints on the punctured curve. -/
def logTrace (x : ℝ) (hx : 0 < x) (ha : (x : ℂ) ∈ AlgNumbers) : Trace where
  point := logPath x
  ne_zero := logPath_ne_zero x
  ne_one := logPath_ne_one x
  smooth := by
    have hc : ContDiff ℝ 1 (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
    unfold logPath
    fun_prop
  left := by
    simp only [logPath, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    exact AlgNumbers.neg_mem AlgNumbers.one_mem
  right := by
    rw [logPath, Complex.ofReal_one, one_mul, ← Complex.ofReal_exp, Real.exp_log hx]
    exact AlgNumbers.neg_mem ha

/-- The ordinary real logarithm is given by the length-one B word. -/
theorem log_word (x : ℝ) (hx : 0 < x) (ha : (x : ℂ) ∈ AlgNumbers) :
    (Real.log x : ℂ) = (logTrace x hx ha).word [B] 1 := by
  have e (t : ℝ) : (logTrace x hx ha).pull B t = (Real.log x : ℂ) := by
    rw [Trace.pull_B]
    change deriv (logPath x) t / logPath x t = _
    rw [(logPath_hasDeriv x t).deriv, mul_div_cancel_left₀ _ (logPath_ne_zero _ _)]
  rw [Trace.word_cons]
  simp only [e, Trace.word_nil, mul_one, intervalIntegral.integral_const, sub_zero, one_smul]

end OddZeta.Curve
end

/-! ## Curve-period field membership of zeta values and logarithms (§9) -/

noncomputable section
namespace OddZeta.Curve

open KaehlerDifferential Polynomial

/-- The module of differentials of the open affine curve has rank one at each
point, by localization from the polynomial ring. -/
theorem coord_rank : Module.rankAtStalk (R := Coord) Ω[Coord⁄AlgNumbers] = 1 := by
  have h := IsLocalizedModule.isBaseChange (Submonoid.powers punctures) Coord
    (KaehlerDifferential.map AlgNumbers AlgNumbers (AlgNumbers)[X] Coord)
  have hp := (Module.rankAtStalk_eq_of_equiv
    (KaehlerDifferential.polynomialEquiv AlgNumbers)).trans Module.rankAtStalk_self
  funext p
  rw [Module.rankAtStalk_isBaseChange h p, hp]
  rfl

/-- Every word on one of the specified traces is a generator of the curve-period field. -/
theorem Trace.word_mem (γ : Trace) (l : List (List (Coord × Coord))) :
    γ.word l 1 ∈ curvePeriodField := by
  let : Algebra.Smooth AlgNumbers Coord := coord_smooth
  exact mem_of_smooth γ.ev coord_rank γ.ev_smooth
    (γ.ev_alg γ.left) (γ.ev_alg γ.right) l

/-- The nonzero Tate period belongs to the field by the same loop. -/
theorem tau_mem : tau ∈ curvePeriodField := tau_word.symm ▸ loop.word_mem [B]

/-- The rational Bernoulli coefficients, scaled by powers of the Tate period,
also belong to the field. -/
theorem scalar_mem (s j : ℕ) : scalar s j ∈ curvePeriodField :=
  curvePeriodField.div_mem (curvePeriodField.mul_mem (pow_mem tau_mem s)
    (SubfieldClass.ratCast_mem curvePeriodField _)) (pow_mem tau_mem j)

/-- The weighted integral is a finite combination of ordinary iterated integrals. -/
theorem integral_mem (s : ℕ) : integral s ∈ curvePeriodField := by
  rw [integral_words]
  exact curvePeriodField.sum_mem fun j _ =>
    curvePeriodField.mul_mem (scalar_mem s j)
      (curvePeriodField.mul_mem (natCast_mem curvePeriodField _) (loop.word_mem _))

/-- Every positive integral zeta value of order at least two lies in the field.
This statement uses no approximation or comparison hypothesis. -/
theorem riemannZeta_mem {s : ℕ} (hs : 1 < s) : riemannZeta s ∈ curvePeriodField := by
  rw [loop_formula hs]
  exact curvePeriodField.mul_mem
    (curvePeriodField.div_mem (pow_mem (curvePeriodField.neg_mem curvePeriodField.one_mem) _)
      (curvePeriodField.mul_mem (SubfieldClass.ratCast_mem curvePeriodField _) tau_mem))
    (integral_mem s)

/-- Membership for the real Dirichlet series used in the polynomial construction. -/
theorem zeta_mem {s : ℕ} (hs : 1 < s) : (zetaReal s : ℂ) ∈ curvePeriodField :=
  (zetaReal_eq hs).symm ▸ riemannZeta_mem hs

/-- A real logarithm of a positive algebraic number lies in the curve-period field. -/
theorem log_algebraic_mem {x : ℝ} (hx : 0 < x) (ha : (x : ℂ) ∈ AlgNumbers) :
    (Real.log x : ℂ) ∈ curvePeriodField :=
  (log_word x hx ha).symm ▸ (logTrace x hx ha).word_mem [B]

/-- In particular every positive integer input gives a real logarithm in the field. -/
theorem log_mem {u : ℕ} (hu : 0 < u) : (Real.log u : ℂ) ∈ curvePeriodField :=
  log_algebraic_mem (Nat.cast_pos.mpr hu) (by
    rw [Complex.ofReal_natCast]
    exact natCast_mem _ _)

/-- Multiplication by a rational and translation by a rational preserve membership. -/
theorem rational_error_mem {x : ℝ} (hx : (x : ℂ) ∈ curvePeriodField) (a b : ℚ) :
    (((a : ℝ) * (x - (b : ℝ)) : ℝ) : ℂ) ∈ curvePeriodField := by
  rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ratCast, Complex.ofReal_ratCast]
  exact curvePeriodField.mul_mem (SubfieldClass.ratCast_mem _ _)
    (curvePeriodField.sub_mem hx (SubfieldClass.ratCast_mem _ _))

end OddZeta.Curve
end

#lint+ docBlameThm
