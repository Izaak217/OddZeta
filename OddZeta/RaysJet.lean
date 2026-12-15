module

import Batteries.Tactic.Lint
public import OddZeta.RaysCoefficients
public import OddZeta.FreeStartsRay
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysJet · v0.3.1

The analytic coefficients as a jet over the curve-period field.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Ray

open Filter Finset Curve Topology


open Polynomial FreeStarts

/-- The rational multiplier of the kth power of the logarithmic center. -/
def slopeFactor (A k : ℕ) : ℚ :=
  ((A:ℚ) + 1/2) * (1 + ratio A) / (k+2).factorial

/-- The initial slope on the ray B = A+1, s = k+3. -/
def slope (A k : ℕ) : ℝ := (slopeFactor A k:ℝ) * point A ^ k

/-- Positivity of the slope multiplier holds for all integer parameters. -/
theorem slopeFactor_pos (A k : ℕ) : 0 < slopeFactor A k := by
  have hw := weight_pos A
  unfold slopeFactor
  positivity

/-- Identification with the leading coefficient of the test function in §4. -/
theorem slope_eq_jet {A : ℕ} (hA : 0 < A) (k : ℕ) :
    slope A k = ((A:ℝ)+1/2) * shiftedJet A 0 k 0 / (k+2).factorial := by
  have he : (1 + (ratio A:ℝ)) * (1 - Real.exp (-point A)) = 1 := by
    rw [mul_sub, mul_one, ratio_exp hA]
    ring
  have hd : (1 + (ratio A:ℝ)) = (1 - Real.exp (-point A))⁻¹ := eq_inv_of_mul_eq_one_left he
  simp only [slope, slopeFactor, shiftedJet, iteratedDeriv_zero, test, g, Nat.cast_zero,
    sub_self, mul_zero, Real.exp_zero, one_mul]
  push_cast
  rw [hd]
  ring

/-- The ray slope is transcendental without the joint period input. -/
theorem slope_transcendental {A k : ℕ} (hA : 0 < A) (hk : 0 < k) :
    Transcendental ℚ (slope A k) :=
  scaled_power (point_transcendental hA) (slopeFactor_pos A k).ne' hk

/-- The logarithmic center is a period even for composite bases. -/
theorem point_mem {A : ℕ} (hA : 0 < A) : (point A:ℂ) ∈ curvePeriodField := by
  have hb : (Real.log ((A:ℝ)+1):ℂ) ∈ curvePeriodField := by
    simpa using log_mem (Nat.succ_pos A)
  rw [point, Real.log_div (by positivity) (by positivity), Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_ofNat]
  exact curvePeriodField.mul_mem (by simp) (curvePeriodField.sub_mem hb (log_mem hA))

/-- A rational polynomial at the center is still in the field. -/
theorem poly_mem {A : ℕ} (hA : 0 < A) (P : ℚ[X]) :
    ((aeval (point A) P:ℝ):ℂ) ∈ curvePeriodField := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Complex.ofReal_add]
    exact curvePeriodField.add_mem hp hq
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X,
      Complex.ofReal_mul, Complex.ofReal_pow]
    have hr : (↑(algebraMap ℚ ℝ r) : ℂ) = (r:ℂ) := by
      change (↑(r:ℝ) : ℂ) = _
      push_cast
      rfl
    rw [hr]
    exact curvePeriodField.mul_mem (SubfieldClass.ratCast_mem curvePeriodField _)
      (pow_mem (point_mem hA) n)

/-- The slope belongs to the field. -/
theorem slope_mem {A : ℕ} (hA : 0 < A) (k : ℕ) : (slope A k:ℂ) ∈ curvePeriodField := by
  rw [slope, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ratCast]
  exact curvePeriodField.mul_mem (SubfieldClass.ratCast_mem curvePeriodField _)
    (pow_mem (point_mem hA) _)

/-- The coefficients used in the weighted subspace argument are those
of the explicitly evaluated shifted-derivative polynomials. -/
def data {A k : ℕ} (hA : 0 < A) (hk : 0 < k) : Jet where
  a := slope A k
  b := fun i => aeval (point A) ((delayLambda A k).coeff i.val)
  c := fun i => aeval (point A) ((delayRho A k).coeff i.val)
  ha := slope_mem hA k
  hb := fun _ => poly_mem hA _
  hc := fun _ => poly_mem hA _
  ht := slope_transcendental hA hk

/-- Evaluation of the degree-two offset at each natural delay. -/
theorem data_offset {A k : ℕ} (hA : 0 < A) (hk : 0 < k) (e : ℕ) :
    (data hA hk).offset e = lambda A e k := by
  have ht : (delayLambda A k).natDegree < 3 := Nat.lt_succ_of_le (delay_degrees A k).1
  rw [← (delay_eval hA e k).1, Polynomial.eval_eq_sum_range' ht]
  simp [Jet.offset,data,Finset.sum_range_succ]

/-- Evaluation of the degree-four inverse-linear coefficient at each natural delay. -/
theorem data_corr {A k : ℕ} (hA : 0 < A) (hk : 0 < k) (e : ℕ) :
    (data hA hk).corr e = rho A e k := by
  have ht : (delayRho A k).natDegree < 5 := Nat.lt_succ_of_le (delay_degrees A k).2
  rw [← (delay_eval hA e k).2, Polynomial.eval_eq_sum_range' ht]
  simp [Jet.corr,data,Finset.sum_range_succ]

/-- Nonvanishing for the actual input to the subspace theorem. -/
theorem data_corr_ne {A k : ℕ} (hA : 0 < A) (hk : 0 < k) (e : ℕ) :
    (data hA hk).corr e ≠ 0 := (data_corr hA hk e).symm ▸ rho_ne hA hk e

/-- Distinct positive exponents at a single base give independence
with one, without any geometric assumptions. -/
theorem single_base {ι : Type} [Fintype ι] {k : ι → ℕ} {A : ℕ}
    (hA : 0 < A) (hk : ∀ i, 0 < k i) (hi : Function.Injective k) :
    LinearIndependent ℚ (fun j : Option ι => j.elim 1 (fun i => slope A (k i))) := by
  let m := fun j : Option ι => j.elim 0 k
  let q := fun j : Option ι => j.elim 1 (fun i => slopeFactor A (k i))
  have hm : Function.Injective m := by
    rintro (_ | i) (_ | j) he
    · rfl
    · exact ((hk j).ne he).elim
    · exact ((hk i).ne' he).elim
    · exact congrArg some (hi he)
  have hq : ∀ j, q j ≠ 0 := by
    rintro (_ | i)
    · exact one_ne_zero
    · exact (slopeFactor_pos _ _).ne'
  convert independent_powers hm hq (point_transcendental hA) using 1
  funext j
  cases j with
  | none => simp [m,q]
  | some i => rfl

/-- On the original ray the slope is the original diagonal coefficient. -/
theorem slope_one (k : ℕ) : slope 1 k = kappa k := by
  rw [slope, slopeFactor, ratio, point, kappa_eq, center]
  norm_num
  ring

end OddZeta.Asym.Ray
end

#lint+ docBlameThm
