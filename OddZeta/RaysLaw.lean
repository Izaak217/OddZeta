module

import Batteries.Tactic.Lint
public import OddZeta.RaysMoments
public import OddZeta.WitnessPhase
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysLaw · v0.3.1

The tilted density and exact mean identity for the genuine polynomial grid.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Ray

open Filter Finset Curve Topology


open PowerSeries Kernel MeasureTheory Set Real

variable {A : ℕ}

/-- Probability density at the unshifted point on the ray. -/
def density (A n : ℕ) (t : ℝ) : ℝ :=
  Real.exp (-(((A*n:ℕ) : ℝ)*t)) * lapK n t / massF n (A*n)

/-- Strict positivity at each positive input. -/
theorem density_pos (hA : 0 < A) {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    0 < density A n t :=
  div_pos (mul_pos (Real.exp_pos _) (lapK_pos _ ht)) (massF_pos _ (Nat.mul_pos hA hn))

/-- Binomial coefficients of the integrand in a centered moment. -/
theorem density_binomial (A : ℕ) (n k : ℕ) (b t : ℝ) :
    density A n t * (t-b)^k = ∑ i ∈ range (k+1),
      ((k.choose i : ℝ) * (-b)^i / massF n (A*n)) *
        (t^(k-i) * Real.exp (-(((A*n:ℕ) : ℝ)*t)) * lapK n t) := by
  rw [density, sub_eq_neg_add, add_pow, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

/-- The exponential tilt keeps every centered power integrable. -/
theorem density_integrable (hA : 0 < A) {n : ℕ} (hn : 0 < n) (k : ℕ) (b : ℝ) :
    IntegrableOn (fun t => density A n t * (t-b)^k) (Ioi 0) := by
  simp_rw [density_binomial]
  exact integrable_finsetSum _ fun _ _ =>
    Integrable.const_mul (lapK_integrable _ _ (Nat.mul_pos hA hn)) _

/-- Centered moments as coefficients, with both factorials and normalization. -/
theorem density_moment (hA : 0 < A) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    centered A (density A) n k = eg (shifted n (A*n) (point A)) k / massF n (A*n) := by
  unfold centered Asym.expect
  simp_rw [density_binomial]
  rw [integral_finsetSum, shifted, eg_mul, sum_div]
  · apply sum_congr rfl
    intro i _
    rw [integral_const_mul, lapK_moment _ _ (Nat.mul_pos hA hn), eg, eg, lift_coeff, scalarExp_coeff,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))]
    ring
  · exact fun _ _ => Integrable.const_mul (lapK_integrable _ _ (Nat.mul_pos hA hn)) _

/-- The density has mass one. -/
theorem density_mass (hA : 0 < A) {n : ℕ} (hn : 0 < n) : centered A (density A) n 0 = 1 := by
  rw [density_moment hA hn, shifted, eg_mul]
  simp only [Nat.zero_add, sum_range_one, Nat.choose_zero_right, Nat.cast_one, eg,
    Nat.factorial_zero, one_mul, scalarExp_coeff, pow_zero, div_one, Nat.sub_zero, lift_coeff]
  exact div_self (massF_pos n (Nat.mul_pos hA hn)).ne'

/-- The logarithmic derivative gives exactly the cumulant convention of §4. -/
theorem cumulant_eq (n j : ℕ) :
    eg (cumulants n (A*n) (point A)) j = cumulant A n j := by
  rw [eg, cumulants, map_sub, coeff_C, lift_coeff, show (4 : ℚ⟦X⟧) = C (4 : ℚ) from
    (map_ofNat _ _).symm, coeff_C_mul, map_sum, cumulant,harmonic]
  simp only [pole_coeff, Rat.cast_mul, Rat.cast_sum, Rat.cast_div, Rat.cast_pow,
    Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat]
  by_cases hj : j = 0
  · subst j
    simp
  · rw [ite_eq_right hj]
    ring

/-- Moment-cumulant recursion for the explicit signed-kernel construction. -/
theorem density_recurrence (hA : 0 < A) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    centered A (density A) n (k+1) =
      ∑ j ∈ range (k+1), (k.choose j : ℝ) * cumulant A n j *
        centered A (density A) n (k-j) := by
  rw [density_moment hA hn, ← eg_deriv, shifted_deriv _ (Nat.mul_pos hA hn), eg_mul, sum_div]
  apply sum_congr rfl
  intro j _
  rw [cumulant_eq, density_moment hA hn, mul_div_assoc]

/-- Discharge all assumptions about the distribution, for all n≥1. -/
theorem density_law (hA : 0 < A) : Law A (density A) where
  pos := hA
  nonneg _ hn _ ht := (density_pos hA hn ht).le
  integrable _ hn k := density_integrable hA hn k _
  mass _ hn := density_mass hA hn
  recurrence _ hn k := density_recurrence hA hn k


/-- The polynomial growth condition from the diagonal estimate may be
recentered at any point. -/
theorem growth_at (c : ℝ) {f : ℝ → ℝ} (hg : Growth f) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x : ℝ, 0 < x →
      |f x| ≤ C * (max 1 |x-c|)^d := by
  obtain ⟨d,C,hC,h⟩ := hg
  refine ⟨d, C*(1+|c-center|)^d,by positivity,?_⟩
  intro x hx
  apply (h x hx).trans
  rw [mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hC
  apply pow_le_pow_left₀ (by positivity)
  have hm : 1 ≤ max 1 |x-c| := le_max_left _ _
  refine max_le (one_le_mul_of_one_le_of_one_le (by simp) hm) ?_
  rw [add_mul,one_mul]
  exact (abs_sub_le x c center).trans (add_le_add (le_max_right _ _)
    (le_mul_of_one_le_right (abs_nonneg _) hm))

namespace Law
variable {w : ℕ → ℝ → ℝ}

/-- The underlying density is integrable. -/
theorem density_integrable (M : Law A w) {n : ℕ} (hn : 0 < n) :
    IntegrableOn (w n) (Set.Ioi 0) := by
  simpa using M.integrable n hn 0

/-- A bound by two moments controls absolute integrability and the integral. -/
theorem dominate (M : Law A w) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioi 0)) {d e : ℕ} {C : ℝ}
    (hb : ∀ x : ℝ, 0 < x → |f x| ≤ C * ((x-point A)^d + (x-point A)^e))
    {n : ℕ} (hn : 0 < n) :
    IntegrableOn (fun t => w n t * f t) (Set.Ioi 0) ∧
      |expect w n f| ≤ C * (centered A w n d + centered A w n e) := by
  let p := fun i (t : ℝ) => w n t * (t-point A)^(i:ℕ)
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
theorem test_integrable (M : Law A w) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ⊤ f (Set.Ioi 0)) (hg : Growth f) {n : ℕ} (hn : 0 < n) :
    IntegrableOn (fun t => w n t * f t) (Set.Ioi 0) := by
  obtain ⟨d,C,hC,hg⟩ := growth_at (point A) hg
  suffices he : ∀ x : ℝ, 0 < x → |f x| ≤ C * ((x-point A)^0 + (x-point A)^(2*d)) from
    (M.dominate hf.continuousOn he hn).1
  intro x hx
  apply (hg x hx).trans
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [pow_zero, ← (even_two_mul d).pow_abs]
  rcases le_total |x-point A| 1 with h | h
  · rw [max_eq_left h, one_pow]
    exact le_add_of_nonneg_right (by positivity)
  · rw [max_eq_right h]
    exact (pow_le_pow_right₀ h (by omega : d ≤ 2*d)).trans
      (le_add_of_nonneg_left zero_le_one)

end Law

/-- Normalization of both shifted integrals. -/
theorem tilt_formula (hA : 0 < A) {n : ℕ} (hn : 0 < n) (e : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    exp (-(((A*n+e : ℕ) : ℝ)*t)) * lapK n t * f t =
      massF n (A*n) * (density A n t * tilt e f t) := by
  rw [density, tilt, Nat.cast_add, add_mul, neg_add, exp_add]
  have hz := (massF_pos n (Nat.mul_pos hA hn)).ne'
  field_simp

/-- The original two terms for integration by parts are integrable. -/
theorem tilt_integrable (hA : 0 < A) {n : ℕ} (hn : 0 < n) (e : ℕ) {f : ℝ → ℝ}
    (hs : ContDiffOn ℝ ⊤ f (Ioi 0)) (hg : Growth f) :
    IntegrableOn (fun t => exp (-(((A*n+e : ℕ) : ℝ)*t)) * lapK n t * f t) (Ioi 0) := by
  simp_rw [tilt_formula hA hn e f]
  exact Integrable.const_mul
    ((density_law hA).test_integrable (tilt_smooth e hs) (tilt_growth e hg) hn) _

/-- Integration of the product-rule identity. -/
theorem tilt_deriv_expect (hA : 0 < A) {k n : ℕ} (hk : 0 < k) (hn : 0 < n) (e : ℕ) :
    expect (density A) n (deriv (tilt e (g k))) =
      expect (density A) n (tilt e (deriv (g k))) - (e : ℝ) * expect (density A) n (tilt e (g k)) := by
  have hd := (density_law hA).test_integrable
    (tilt_smooth e ((g_smooth k).deriv_of_isOpen isOpen_Ioi le_top))
    (tilt_growth e (g_deriv_growth hk)) hn
  have hg := (density_law hA).test_integrable (tilt_smooth e (g_smooth k))
    (tilt_growth e (g_growth hk)) hn
  unfold expect
  rw [← integral_const_mul, ← integral_sub hd (Integrable.const_mul hg _)]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  simp only [tilt_deriv e k ht]
  ring

/-- The mean identity also holds for every adjacent or further shifted row. -/
theorem tilted_mean (hA : 0 < A) {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (e : ℕ) :
    (k+2).factorial * (J k (A*n+e) n / massF n (A*n)) =
      middle A * n * expect (density A) n (tilt e (g k)) -
        expect (density A) n (deriv (tilt e (g k))) := by
  have h := parts hk (Nat.add_pos_left (Nat.mul_pos hA hn) e) n
    (tilt_integrable hA hn e (g_smooth k) (g_growth hk))
    (tilt_integrable hA hn e ((g_smooth k).deriv_of_isOpen isOpen_Ioi le_top) (g_deriv_growth hk))
  unfold boundary at h
  simp_rw [tilt_formula hA hn, integral_const_mul] at h
  rw [tilt_deriv_expect hA hk hn]
  unfold expect
  rw [← mul_div_assoc, h, Nat.cast_add,Nat.cast_mul,middle]
  have hz := (massF_pos n (Nat.mul_pos hA hn)).ne'
  field_simp
  ring


/-- The analytic phase and the witness selector use precisely the same
signed rational normalization. -/
theorem ray_eq (hA : 0 < A) {n : ℕ} (hn : 0 < n) (k e : ℕ) :
    Witness.ray k A n e = J k (A*n+e) n / massF n (A*n) := by
  rw [Witness.ray, Witness.signedGrid, rectangle _ _ (Nat.add_pos_left (Nat.mul_pos hA hn) _),
    massF_formula _ (Nat.mul_pos hA hn)]
  push_cast
  rw [inv_pow,div_inv_eq_mul]
  ring

/-- Strict positivity is inherited from the actual tail. -/
theorem ray_pos (hA : 0 < A) {n : ℕ} (hn : 0 < n) (k e : ℕ) :
    0 < Witness.ray k A n e := by
  rw [ray_eq hA hn]
  exact div_pos (J_pos _ _ (Nat.add_pos_left (Nat.mul_pos hA hn) _))
    (massF_pos _ (Nat.mul_pos hA hn))

/-- Delaying the start removes positive summands and keeps the same grid. -/
theorem ray_antitone (hA : 0 < A) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Antitone (Witness.ray k A n) := by
  intro e f hef
  rw [ray_eq hA hn,ray_eq hA hn]
  apply div_le_div_of_nonneg_right _ (massF_pos _ (Nat.mul_pos hA hn)).le
  let d := f-e
  have hu : 0 < A*n+e := Nat.add_pos_left (Nat.mul_pos hA hn) _
  have hs := (J_hasSum k n hu).summable
  unfold J
  rw [← hs.sum_add_tsum_nat_add d]
  apply le_add_of_nonneg_of_le
  · exact sum_nonneg (fun i _ => Rat.cast_nonneg.mpr
      (term_pos k n (u := A*n+e+i) (by omega)).le)
  · exact le_of_eq (tsum_congr (fun i => by rw [show A*n+f+i = A*n+e+(i+d) by unfold d; omega]))

end OddZeta.Asym.Ray
end

#lint+ docBlameThm
