module

import Batteries.Tactic.Lint
public import OddZeta.GridPhase
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat

/-! # OddZeta.CoefficientBounds · v0.2.0 -/

@[expose] public section

/-! ## Uniform coefficient bounds in the rectangle (§2)

The first pole controls the decrease in successive coefficients.
The formal logarithmic derivative then controls their increase.
This gives bounds polynomial in N+r after dividing by the constant
coefficient, without a random-variable construction.
-/

namespace OddZeta.Kernel.Entropy
open Finset PowerSeries

/-- The kernel with one copy of the initial pole removed is positive. -/
theorem removed_pos (r k : ℕ) {u : ℕ} (hu : 0 < u) :
    0 < coeff k (D u * F r u) := by
  have h : D u * F r u = pole u ^ 3 * tail r u := by
    rw [F, show 4 = 1+3 by decide, pow_add, pow_one, ← mul_assoc, ← mul_assoc,
      D_pole hu, one_mul]
  rw [h]
  exact coeff_pos_mul (pole_pow_pos hu 2) (tail_nonneg r u).1 (tail_nonneg r u).2 k

/-- A one-step lower bound on the coefficient ratio. -/
theorem lower_step (r k : ℕ) {u : ℕ} (hu : 0 < u) :
    coeff k (F r u) ≤ (u : ℚ) * coeff (k+1) (F r u) := by
  have h := removed_pos r (k+1) hu
  rw [D, sub_mul, map_sub, coeff_C_mul, coeff_succ_X_mul] at h
  exact (sub_pos.mp h).le

/-- Iterated lower bound, also used in the upper estimate. -/
theorem lower_shift (r k d : ℕ) {u : ℕ} (hu : 0 < u) :
    coeff k (F r u) ≤ (u : ℚ)^d * coeff (k+d) (F r u) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, mul_assoc, ← Nat.add_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left (lower_step _ _ hu) (by positivity))

/-- Every summand of a logarithmic-derivative convolution is dominated
by the coefficient at the same index. -/
theorem pole_convolution (r k i : ℕ) {u : ℕ} (hu : 0 < u) :
    coeff k (pole (u+i) * F r u) ≤ ((k:ℚ)+1) * coeff k (F r u) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j l => coeff j (pole (u+i)) * coeff l (F r u))]
  have h (j : ℕ) (hj : j ∈ range (k+1)) :
      coeff j (pole (u+i)) * coeff (k-j) (F r u) ≤ coeff k (F r u) := by
    have ht := lower_shift r (k-j) j hu
    rw [Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hj))] at ht
    rw [pole_coeff, one_div, inv_mul_le_iff₀ (by positivity)]
    refine ht.trans (mul_le_mul_of_nonneg_right ?_ (F_positive r hu k).le)
    exact (pow_le_pow_left₀ (Nat.cast_nonneg u)
      (Nat.cast_le.mpr (by omega : u ≤ u+i)) _).trans
      (pow_le_pow_right₀ (Nat.one_le_cast.mpr (by omega : 1 ≤ u+i)) (by omega))
  simpa [nsmul_eq_mul] using sum_le_sum h

/-- The logarithmic derivative yields an upper bound for one step. -/
theorem upper_step (r k : ℕ) {u : ℕ} (hu : 0 < u) :
    coeff (k+1) (F r u) ≤ (4*((r:ℚ)+1)) * coeff k (F r u) := by
  have h := congrArg (coeff k) (F_deriv r hu)
  rw [coeff_derivative, mul_assoc, show (4 : ℚ⟦X⟧) = C 4 from (map_ofNat _ _).symm,
    coeff_C_mul, sum_mul, map_sum] at h
  have hs := sum_le_sum (s := range (r+1)) (fun i _ => pole_convolution r k i hu)
  rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_succ] at hs
  apply (mul_le_mul_iff_left₀ (show 0 < (k:ℚ)+1 by positivity)).mp
  rw [h]
  exact (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℚ) ≤ 4)).trans_eq (by ring)

/-- Exponential in k but polynomial in the two variable indices. -/
theorem upper_bound (r k : ℕ) {u : ℕ} (hu : 0 < u) :
    coeff k (F r u) ≤ (4*((r:ℚ)+1))^k * coeff 0 (F r u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact (upper_step _ _ hu).trans (mul_le_mul_of_nonneg_left ih (by positivity))

/-- Comparison with the centered kernel at every coefficient. -/
theorem centered (r k : ℕ) {u : ℕ} (hu : 0 < u) :
    (r:ℚ) * coeff k (F r u) ≤ coeff k (G r u) ∧
      coeff k (G r u) ≤ (2*(u:ℚ)+r)*coeff k (F r u) := by
  have hd : coeff k (D u * F r u) ≤ (u:ℚ) * coeff k (F r u) := by
    rw [D, sub_mul, map_sub, coeff_C_mul]
    apply sub_le_self
    cases k with
    | zero => rw [coeff_zero_X_mul]
    | succ k => rw [coeff_succ_X_mul]; exact (F_positive _ hu _).le
  rw [G, add_mul, mul_assoc, map_add, coeff_natCast_mul,
    show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat _ _).symm, coeff_C_mul]
  constructor <;> linarith only [hd, removed_pos r k hu]

end OddZeta.Kernel.Entropy

/-! ## Two polynomial bounds after normalizing the integral (§2)

Multiplying by the fourth power of the binomial coefficient absorbs
the only nonpolynomial part of the integral. The initial term gives
the lower estimate. The upper estimate follows by comparison with
the convergent series for the third zeta value.
-/

namespace OddZeta.Kernel.Entropy
open PowerSeries
open scoped Topology

/-- The scale after removing the binomial part of the decay. -/
noncomputable def weight (k u r : ℕ) : ℝ :=
  (scale k : ℝ) * ((u+r).choose r : ℝ)^4

/-- The weight is positive even at the boundaries. -/
theorem weight_pos (k u r : ℕ) : 0 < weight k u r :=
  mul_pos (Rat.cast_pos.mpr (scale_pos _))
    (pow_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) _)

/-- Contribution of an arbitrary start to the normalized sum. -/
theorem weight_term (k u r v : ℕ) :
    weight k u r * term k r v =
      ((u+r).choose r : ℝ)^4 * ((coeff k (G r v) : ℚ) : ℝ) := by
  have h := (Rat.cast_pos (K := ℝ) |>.mpr (scale_pos k)).ne'
  rw [weight, term, Rat.cast_div]
  field_simp

/-- The first term retains a polynomial fraction of the mass. -/
theorem first_term (k : ℕ) {u r : ℕ} (hu : 0 < u) (hr : 0 < r) :
    1 / ((u+r:ℕ):ℝ)^(k+4) ≤ weight k u r * term k r u := by
  have hc : 0 < ((u+r).choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hd : coeff 0 (F r u) ≤ (u:ℚ)^k * coeff k (G r u) := by
    have h := lower_shift r 0 k hu
    rw [Nat.zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      ((le_mul_of_one_le_left (F_positive _ hu _).le (Nat.one_le_cast.mpr hr)).trans
      (centered r k hu).1) (by positivity))
  have he : massF r u ≤ (u:ℝ)^k * ((coeff k (G r u) : ℚ) : ℝ) := by
    simpa only [massF, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast] using
      (Rat.cast_le (K := ℝ) |>.mpr hd)
  rw [weight_term]
  have hl : 1 / ((u+r:ℕ):ℝ)^(k+4) ≤ 1 / (u:ℝ)^(k+4) :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) _)
  apply hl.trans
  calc
    _ = ((u+r).choose r : ℝ)^4 / (u:ℝ)^k * massF r u := by
      rw [massF_formula _ hu, pow_add]
      field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left he (by positivity :
      0 ≤ ((u+r).choose r : ℝ)^4 / (u:ℝ)^k)).trans_eq (by field_simp)

/-- Moving the abscissa to the right decreases the binomial factor. -/
theorem mass_tail (r : ℕ) {u v : ℕ} (hu : 0 < u) (hv : u ≤ v) :
    ((u+r).choose r : ℝ)^4 * massF r v ≤ 1/(v:ℝ)^4 := by
  have ht := hu.trans_le hv
  have hc : 0 < ((u+r).choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h : ((u+r).choose r : ℝ) ≤ ((v+r).choose r : ℝ) :=
    Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega))
  have hp := hc.trans_le h
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le h 4) (massF_pos _ ht).le).trans_eq
  rw [massF_formula _ ht]
  field_simp

/-- Uniform majorant with a summable cubic tail. -/
theorem majorant (k r : ℕ) {u : ℕ} (hu : 0 < u) (j : ℕ) :
    weight k u r * term k r (u+j) ≤
      (3*4^k*((u+r:ℕ):ℝ)^(k+1)) * (1 / ((j:ℝ)+1)^3) := by
  let v := u+j
  let M := ((u+r:ℕ):ℝ)
  let B := ((u+r).choose r : ℝ)^4
  have hv : 0 < v := by unfold v; omega
  have hb : 0 ≤ B := by unfold B; positivity
  have hm : 0 < M := by unfold M; positivity
  have hv' : 1 ≤ (v:ℝ) := Nat.one_le_cast.mpr hv
  have hr : (r:ℝ)+1 ≤ M := by
    unfold M
    rw [← Nat.cast_add_one]
    exact Nat.cast_le.mpr (by omega)
  have hl : 2*(v:ℝ)+r ≤ 3*M*v := by nlinarith
  have ht := (centered r k hv).2.trans
    (mul_le_mul_of_nonneg_left (upper_bound r k hv) (by positivity))
  have ht' : ((coeff k (G r v) : ℚ) : ℝ) ≤
      (2*(v:ℝ)+r)*((4*((r:ℝ)+1))^k * massF r v) := by
    simpa [massF] using (Rat.cast_le (K := ℝ) |>.mpr ht)
  have hh : 0 < massF r v := massF_pos r hv
  have ht'' : B * massF r v ≤ 1/(v:ℝ)^4 := mass_tail r hu (by unfold v; omega)
  rw [weight_term]
  refine (mul_le_mul_of_nonneg_left ht' hb).trans ?_
  calc
    _ ≤ B * ((3*M*v)*((4*M)^k * massF r v)) := by gcongr
    _ = ((3*M*v)*(4*M)^k) * (B * massF r v) := by ring
    _ ≤ ((3*M*v)*(4*M)^k) * (1/(v:ℝ)^4) :=
      mul_le_mul_of_nonneg_left ht'' (by positivity)
    _ = 3*4^k*M^(k+1) * (1/(v:ℝ)^3) := by
      rw [mul_pow, pow_succ M]
      field_simp
    _ ≤ _ := by
      have hj : (j:ℝ)+1 ≤ v := by
        rw [← Nat.cast_add_one]
        exact Nat.cast_le.mpr (by unfold v; omega)
      change _ ≤ 3*4^k*M^(k+1)*(1/((j:ℝ)+1)^3)
      gcongr

/-- Uniform bounds for every positive pair of indices. -/
theorem normalized (k : ℕ) {u r : ℕ} (hu : 0 < u) (hr : 0 < r) :
    1 / ((u+r:ℕ):ℝ)^(k+4) ≤ weight k u r * J k u r ∧
    weight k u r * J k u r ≤ 3*4^k*((u+r:ℕ):ℝ)^(k+1) * zetaReal 3 := by
  have h := (J_hasSum k r hu).mul_left (weight k u r)
  rw [rectangle _ _ hu]
  constructor
  · have ht := h.summable.le_tsum 0 (fun i _ =>
      mul_nonneg (weight_pos _ _ _).le (Rat.cast_nonneg.mpr
        (term_pos k r (by omega : 0 < u+i)).le))
    rw [h.tsum_eq, Nat.add_zero] at ht
    exact (first_term k hu hr).trans ht
  · exact hasSum_le (majorant k r hu) h
      ((zetaReal_summable (by decide : 1 < 3)).hasSum.mul_left _)

end OddZeta.Kernel.Entropy

/-! ## An elementary uniform entropy estimate for binomial coefficients (§2)

The term of index r in (r+u)^(u+r) is the largest one. Bounding
the sum between its largest summand and (u+r+1) times that summand
gives an explicit logarithmic error without Stirling's formula.
-/

namespace OddZeta.Kernel.Entropy
open Finset Real

/-- Unnormalized binomial mass. -/
def mass (u r i : ℕ) : ℕ := r^i * u^(u+r-i) * (u+r).choose i

/-- An exact exchange between neighboring summands. -/
theorem exchange {u r i : ℕ} (hi : i < u+r) :
    mass u r (i+1) * ((i+1)*u) = mass u r i * ((u+r-i)*r) := by
  rw [mass, mass, pow_succ r,
    show u+r-i = u+r-(i+1)+1 by omega, pow_succ u]
  have h := Nat.choose_succ_right_eq (u+r) i
  rw [show u+r-i = u+r-(i+1)+1 by omega] at h
  calc
    _ = (r^i*u^(u+r-(i+1))*r*u) * ((u+r).choose (i+1)*(i+1)) := by ring
    _ = _ := by rw [h]; ring

/-- Weights increase up to the designated index. -/
theorem rising {u r i : ℕ} (hu : 0 < u) (hi : i < r) :
    mass u r i ≤ mass u r (i+1) := by
  have hm : (i+1)*u ≤ (u+r-i)*r := by
    rw [mul_comm (i+1)]
    exact Nat.mul_le_mul (by omega) hi
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (i+1)*u by positivity)
  rw [exchange (by omega)]
  exact Nat.mul_le_mul_left _ hm

/-- Weights decrease after the designated index. -/
theorem falling {u r i : ℕ} (hu : 0 < u) (hi : r ≤ i) (hj : i < u+r) :
    mass u r (i+1) ≤ mass u r i := by
  have hm : (u+r-i)*r ≤ (i+1)*u := by
    rw [mul_comm (i+1)]
    exact Nat.mul_le_mul (by omega) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (i+1)*u by positivity)
  rw [exchange hj]
  exact Nat.mul_le_mul_left _ hm

/-- The mode is attained at r. -/
theorem modal {u r i : ℕ} (hu : 0 < u) (hi : i ≤ u+r) :
    mass u r i ≤ mass u r r := by
  rcases le_total i r with h | h
  · clear hi
    induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i hi ih => exact (rising hu hi).trans ih
  · induction i, h using Nat.le_induction with
    | base => exact le_rfl
    | succ i h ih => exact (falling hu h hi).trans (ih (by omega))

/-- The two-sided comparison of the full sum with the maximal term. -/
theorem mass_bounds {u r : ℕ} (hu : 0 < u) :
    mass u r r ≤ (u+r)^(u+r) ∧ (u+r)^(u+r) ≤ (u+r+1)*mass u r r := by
  have h : (u+r)^(u+r) = ∑ i ∈ range (u+r+1), mass u r i := by
    rw [show u+r = r+u by omega, add_pow]
    simp only [mass, add_comm r u, Nat.cast_id]
  rw [h]
  refine ⟨single_le_sum (f := mass u r) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (by omega : r < u+r+1)), ?_⟩
  simpa using sum_le_sum (s := range (u+r+1)) (fun i hi =>
    modal (r := r) hu (Nat.le_of_lt_succ (mem_range.mp hi)))

/-- Proportion of convolution order in the total size. -/
noncomputable def fraction (u r : ℕ) : ℝ := (r:ℝ)/((u+r:ℕ):ℝ)

/-- The entropy term without divisions. -/
theorem entropy_formula {u r : ℕ} (hu : 0 < u) (hr : 0 < r) :
    ((u+r:ℕ):ℝ) * binEntropy (fraction u r) =
      ((u+r:ℕ):ℝ) * log (u+r:ℕ) - r*log r - u*log u := by
  have h : 1 - fraction u r = (u:ℝ)/((u+r:ℕ):ℝ) := by
    rw [fraction, Nat.cast_add]
    field_simp
    ring
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, h, fraction]
  simp only [negMulLog_def]
  rw [log_div (by positivity) (by positivity),
    log_div (by positivity) (by positivity)]
  field_simp
  rw [Nat.cast_add]
  ring

/-- Explicit entropy error at every pair of positive indices. -/
theorem entropy_bounds {u r : ℕ} (hu : 0 < u) (hr : 0 < r) :
    log ((u+r).choose r : ℝ) ≤ ((u+r:ℕ):ℝ) * binEntropy (fraction u r) ∧
    ((u+r:ℕ):ℝ) * binEntropy (fraction u r) ≤ log ((u+r).choose r : ℝ) +
      log ((u+r+1:ℕ):ℝ) := by
  have hc : 0 < (u+r).choose r := Nat.choose_pos (by omega)
  have hm : 0 < mass u r r := by unfold mass; positivity
  obtain ⟨hl,hh⟩ := mass_bounds (r := r) hu
  have h1 := log_le_log (Nat.cast_pos (α := ℝ) |>.mpr hm) (Nat.cast_le.mpr hl)
  have h2 := log_le_log (Nat.cast_pos (α := ℝ) |>.mpr
    (by positivity : 0 < (u+r)^(u+r))) (Nat.cast_le.mpr hh)
  have ht : log (mass u r r) = r * log r + u * log u + log ((u+r).choose r : ℝ) := by
    rw [mass, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow]
  rw [ht, Nat.cast_pow, log_pow] at h1
  rw [Nat.cast_pow, log_pow, Nat.cast_mul, log_mul (by positivity) (by positivity), ht] at h2
  rw [entropy_formula hu hr]
  constructor <;> linarith only [h1,h2]

/-- The central specialization uses the same error estimate. -/
theorem central_log {r : ℕ} (hr : 0 < r) :
    log r.centralBinom ≤ 2*(r:ℝ)*log 2 ∧
    2*(r:ℝ)*log 2 ≤ log r.centralBinom + log ((r+r+1:ℕ):ℝ) := by
  have h := entropy_bounds hr hr
  have hf : fraction r r = (2:ℝ)⁻¹ := by
    rw [fraction, ← two_mul, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  have he : ((r+r:ℕ):ℝ) = 2*r := by rw [Nat.cast_add, two_mul]
  rw [hf, binEntropy_two_inv, he] at h
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul r]
  exact h

/-- A single logarithm controls both combinatorial error terms. -/
theorem tiny_log {n j : ℕ} (hn : 2 ≤ n) (hj : 0 < j) (hb : j ≤ 2*n) :
    log (j:ℝ) ≤ 2 * log (n:ℝ) := by
  have h : j ≤ n^2 := hb.trans (by rw [pow_two]; exact Nat.mul_le_mul_right _ hn)
  have e := log_le_log (Nat.cast_pos (α := ℝ) |>.mpr hj) (Nat.cast_le.mpr h)
  rw [Nat.cast_pow, log_pow, Nat.cast_ofNat] at e
  exact e

end OddZeta.Kernel.Entropy

/-! ## Uniform entropy law for all positive starts and orders (§2)

The explicit error constant depends only on k=s−3. No restriction is
made on the ratio between the start u and the convolution order r.
-/

namespace OddZeta.Kernel.Entropy
open Real

/-- Principal decay rate as a function of r/(u+r). -/
noncomputable def decay (x : ℝ) : ℝ := 4 * binEntropy x + 2*x*log 2

/-- Evaluation at the finite proportion. -/
theorem total_decay {u r : ℕ} (hu : 0 < u) :
    ((u+r:ℕ):ℝ) * decay (fraction u r) =
      4*(((u+r:ℕ):ℝ) * binEntropy (fraction u r)) + 2*(r:ℝ)*log 2 := by
  rw [decay, fraction]
  field_simp

/-- Logarithm of the positive normalization factor. -/
theorem weight_log (k u r : ℕ) :
    log (weight k u r) = log (scale k : ℝ) + 4*log ((u+r).choose r : ℝ) := by
  have hs := Rat.cast_pos (K := ℝ) |>.mpr (scale_pos k)
  have hc : 0 < (u+r).choose r := Nat.choose_pos (by omega)
  rw [weight, log_mul hs.ne' (by positivity), log_pow, Nat.cast_ofNat]

/-- Logarithmic translation of the exact rectangle equation. -/
theorem integral_log (k r : ℕ) {u : ℕ} (hu : 0 < u) :
    log (J k u r) = log r.centralBinom - log 2 +
      log |zetaReal (k+3) - (R k u r : ℝ)| := by
  have hz := (Rat.cast_ne_zero (α := ℝ) |>.mpr (Z_ne r))
  have hR := sub_ne_zero.mpr (R_ne k r hu).symm
  rw [rectangle k r hu, log_mul hz hR, Real.log_abs, Z]
  have hc := Nat.centralBinom_pos r
  push_cast
  rw [log_div (by positivity) (by norm_num), log_mul (by norm_num) (by positivity),
    log_pow, log_neg_eq_log, log_one, mul_zero, zero_add]

/-- Upper-bound constant for a normalized series tail. -/
noncomputable def tailConstant (k : ℕ) : ℝ := 3*4^k * zetaReal 3

/-- The integral after normalization is bounded by powers of the total size. -/
theorem normalized_log (k : ℕ) {u r : ℕ} (hu : 0 < u) (hr : 0 < r) :
    -((k:ℝ)+4)*log (u+r:ℕ) ≤ log (weight k u r * J k u r) ∧
    log (weight k u r * J k u r) ≤ log (tailConstant k) + ((k:ℝ)+1)*log (u+r:ℕ) := by
  obtain ⟨hl,hh⟩ := normalized k hu hr
  have h₀ := zetaReal_pos (by decide : 1 < 3)
  have h₁ := log_le_log (by positivity) hl
  have h₂ := log_le_log (mul_pos (weight_pos k u r) (J_pos k r hu)) hh
  rw [one_div, log_inv, log_pow, Nat.cast_add, Nat.cast_ofNat, ← neg_mul] at h₁
  rw [mul_right_comm (3*4^k), log_mul (by positivity : 3*4^k * zetaReal 3 ≠ 0) (by positivity),
    log_pow, Nat.cast_add_one] at h₂
  exact ⟨h₁,h₂⟩

/-- The fixed part of the logarithmic loss. -/
noncomputable def fixedLoss (k : ℕ) : ℝ :=
  |log (scale k : ℝ)| + |log (tailConstant k)| + log 2

/-- An additive estimate with a universal coefficient of log(u+r) for each k. -/
theorem additive_bound (k : ℕ) {u r : ℕ} (hu : 0 < u) (hr : 0 < r) :
    |log |zetaReal (k+3) - (R k u r : ℝ)| + ((u+r:ℕ):ℝ)*decay (fraction u r)| ≤
      ((k:ℝ)+11) * log (u+r:ℕ) + fixedLoss k := by
  obtain ⟨hl,hh⟩ := normalized_log k hu hr
  rw [log_mul (weight_pos _ _ _).ne' (J_pos k r hu).ne', weight_log, integral_log k r hu]
    at hl hh
  obtain ⟨hc0,hc1⟩ := entropy_bounds hu hr
  obtain ⟨hb0,hb1⟩ := central_log hr
  have hd := tiny_log (by omega : 2 ≤ u+r) (by omega : 0 < u+r+1) (by omega)
  have he := tiny_log (by omega : 2 ≤ u+r) (by omega : 0 < r+r+1) (by omega)
  have hm := log_natCast_nonneg (u+r)
  have ht := log_pos (by norm_num : (1:ℝ) < 2)
  rw [total_decay hu, fixedLoss, abs_le]
  constructor
  · linarith only [hl,hc0,hb0,hm,ht,le_abs_self (log (scale k : ℝ)),
      abs_nonneg (log (tailConstant k))]
  · linarith only [hh,hc1,hb1,hd,he,neg_le_abs (log (scale k : ℝ)),
      le_abs_self (log (tailConstant k))]

/-- A constant independent of both variable indices. -/
noncomputable def errorConstant (k : ℕ) : ℝ := (k:ℝ)+11 + fixedLoss k / log 2

/-- The explicit version of the uniform O_s(log M) estimate. -/
theorem uniform (k : ℕ) {u r : ℕ} (hu : 0 < u) (hr : 0 < r) :
    |log |zetaReal (k+3) - (R k u r : ℝ)| + ((u+r:ℕ):ℝ)*decay (fraction u r)| ≤
      errorConstant k * log (u+r:ℕ) := by
  have ht := log_pos (by norm_num : (1:ℝ) < 2)
  have hl : 0 ≤ fixedLoss k := by unfold fixedLoss; positivity
  have hm : log 2 ≤ log (u+r:ℕ) :=
    log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ u+r by omega))
  refine (additive_bound k hu hr).trans ?_
  rw [errorConstant, add_mul ((k:ℝ)+11)]
  exact add_le_add le_rfl ((div_mul_cancel₀ _ ht.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left hm (div_nonneg hl ht.le)))

end OddZeta.Kernel.Entropy

/-! ## The unique optimal ratio in the entropy law (§2)

The inequality log t ≤ t−1 gives both optimality and uniqueness,
including the endpoints of the full closed interval.
-/

namespace OddZeta.Kernel.Entropy
open Real

/-- Optimal proportion of convolution order in the total size. -/
noncomputable def target : ℝ := √2 / (1+√2)

/-- Optimal exponential decay rate. -/
noncomputable def optimum : ℝ := 4 * log (1+√2)

/-- The optimum is interior. -/
theorem target_pos : 0 < target := by unfold target; positivity

/-- The complementary share of the total size. -/
theorem complement : 1 - target = (1+√2)⁻¹ := by
  unfold target
  field_simp
  ring

/-- Both shares are strictly positive. -/
theorem target_lt_one : target < 1 := by
  apply sub_pos.mp
  rw [complement]
  positivity

/-- The continuous entropy function plus its linear correction. -/
theorem decay_continuous : Continuous decay :=
  (continuous_const.mul binEntropy_continuous).add
    ((continuous_const.mul continuous_id).mul continuous_const)

/-- Contribution of a single coordinate. -/
noncomputable def share (x y : ℝ) : ℝ :=
  x * log y - x * log x

/-- Equality when the two coordinates coincide. -/
theorem share_self (x : ℝ) : share x x = 0 := sub_self _

/-- The strict form of the tangent inequality for unequal coordinates. -/
theorem share_lt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hne : x ≠ y) :
    share x y < y-x := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simpa [share] using hy
  have ht := log_lt_sub_one_of_pos (div_pos hy h)
    ((div_eq_one_iff_eq h.ne').not.mpr hne.symm)
  rw [log_div hy.ne' h.ne'] at ht
  have he := mul_lt_mul_of_pos_left ht h
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ h.ne', mul_one] at he
  exact he

/-- The nonstrict form including coincident coordinates. -/
theorem share_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : share x y ≤ y-x := by
  by_cases he : x = y
  · rw [he, share_self, sub_self]
  exact (share_lt hx hy he).le

/-- Decompose the entropy deficit into the two coordinate terms. -/
theorem deficit (x : ℝ) :
    decay x = optimum + 4 * (share x target + share (1-x) (1-target)) := by
  rw [decay, optimum, binEntropy_eq_negMulLog_add_negMulLog_one_sub, complement]
  simp only [negMulLog_def, share, target, log_div (by positivity : √2 ≠ 0)
    (by positivity : (1:ℝ)+√2 ≠ 0), log_inv, log_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

/-- The exact value at the interior critical proportion. -/
theorem attained : decay target = optimum := by
  rw [deficit, share_self, share_self]
  ring

/-- Every different proportion, including either endpoint, gives strictly less. -/
theorem strict {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) (hne : x ≠ target) :
    decay x < optimum := by
  have h := share_lt h₀ target_pos hne
  have h' := share_le (sub_nonneg.mpr h₁) (sub_pos.mpr target_lt_one)
  rw [deficit]
  linarith only [h,h']

/-- The maximum on the whole closed interval, with its uniqueness condition. -/
theorem unique_max {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) :
    decay x ≤ optimum ∧ (decay x = optimum ↔ x = target) := by
  by_cases he : x = target
  · simp [he, attained]
  have ht := strict h₀ h₁ he
  exact ⟨ht.le, iff_of_false ht.ne he⟩

end OddZeta.Kernel.Entropy

/-! ## Attainment by integer parameters with prescribed total size (§2) -/

namespace OddZeta.Kernel.Entropy
open Filter Real Topology

/-- Actual decay exponent per unit of total size. -/
noncomputable def observed (k u r : ℕ) : ℝ :=
  -log |zetaReal (k+3) - (R k u r : ℝ)| / ((u+r:ℕ):ℝ)

/-- Error after dividing by the total size. -/
noncomputable def loss (k M : ℕ) : ℝ :=
  errorConstant k * (log M / M)

/-- The uniform loss vanishes independently of the ratio of the indices. -/
theorem loss_limit (k : ℕ) : Tendsto (loss k) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h₁ := h.const_mul (errorConstant k)
  rw [mul_zero] at h₁
  exact h₁

/-- Finite comparison of actual and theoretical decay rates. -/
theorem observed_error (k : ℕ) {u r : ℕ} (hu : 0 < u) (hr : 0 < r) :
    |observed k u r - decay (fraction u r)| ≤ loss k (u+r) := by
  have hm : 0 < ((u+r:ℕ):ℝ) := by positivity
  rw [observed, loss, ← mul_div_assoc, div_sub' hm.ne',
    abs_div, abs_of_pos hm]
  apply div_le_div_of_nonneg_right _ hm.le
  rw [neg_sub_left, abs_neg, add_comm]
  exact uniform k hu hr

/-- Universal upper bound, including the cost for a finite size. -/
theorem observed_le (k : ℕ) {u r : ℕ} (hu : 0 < u) (hr : 0 < r) :
    observed k u r ≤ optimum + loss k (u+r) := by
  have hf : fraction u r ≤ 1 := (div_le_one (by positivity)).mpr (Nat.cast_le.mpr (by omega))
  have ht := (unique_max (show 0 ≤ fraction u r by unfold fraction; positivity) hf).1
  linarith only [ht, (abs_le.mp (observed_error k hu hr)).2]

variable {u r : ℕ → ℕ}

/-- If the proportion tends to x then the actual rate tends to the entropy value at x. -/
theorem from_fraction (k : ℕ)
    (hp : ∀ᶠ n in atTop, 0 < u n ∧ 0 < r n)
    (hm : Tendsto (fun n => u n + r n) atTop atTop)
    {x : ℝ} (hx : Tendsto (fun n => fraction (u n) (r n)) atTop (𝓝 x)) :
    Tendsto (fun n => observed k (u n) (r n)) atTop (𝓝 (decay x)) := by
  have hl := decay_continuous.continuousAt.tendsto.comp hx
  have hs := (loss_limit k).comp hm
  have hd : Tendsto (fun n => observed k (u n) (r n) - decay (fraction (u n) (r n)))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hs.neg) hs
    · filter_upwards [hp] with n hn
      exact (abs_le.mp (observed_error k hn.1 hn.2)).1
    · filter_upwards [hp] with n hn
      exact (abs_le.mp (observed_error k hn.1 hn.2)).2
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using hd.add hl

/-- The raw ratio r/u and the fraction of the total size are related exactly. -/
theorem ratio_fraction {a b : ℕ} (ha : 0 < a) :
    fraction a b = ((b:ℝ)/a)/(1+(b:ℝ)/a) := by
  rw [fraction, Nat.cast_add]
  field_simp

/-- Any integer sequence having the optimal ratio attains the rate. -/
theorem from_ratio (k : ℕ)
    (hp : ∀ᶠ n in atTop, 0 < u n ∧ 0 < r n)
    (hm : Tendsto (fun n => u n + r n) atTop atTop)
    (hx : Tendsto (fun n => (r n : ℝ) / u n) atTop (𝓝 (√2))) :
    Tendsto (fun n => observed k (u n) (r n)) atTop (𝓝 optimum) := by
  rw [← attained]
  apply from_fraction k hp hm
  refine (hx.div (tendsto_const_nhds.add hx) (by positivity : (1:ℝ)+√2 ≠ 0)).congr' ?_
  filter_upwards [hp] with n hn
  exact (ratio_fraction hn.1).symm

/-- Round down the desired share of the available total size. -/
noncomputable def orderAt (M : ℕ) : ℕ := ⌊target * M⌋₊

/-- The remaining part of M is the starting index. -/
noncomputable def startAt (M : ℕ) : ℕ := M - orderAt M

/-- Every positive size has a strictly positive remaining start. -/
theorem order_lt {M : ℕ} (hm : 0 < M) : orderAt M < M := by
  apply (Nat.cast_lt (α := ℝ)).mp
  exact (Nat.floor_le (mul_nonneg target_pos.le (Nat.cast_nonneg M))).trans_lt
    (mul_lt_of_lt_one_left (Nat.cast_pos.mpr hm) target_lt_one)

/-- Both indices are eventually positive and exhaust the prescribed size. -/
theorem rounded : ∀ᶠ M : ℕ in atTop, 0 < startAt M ∧ 0 < orderAt M ∧
    startAt M + orderAt M = M := by
  have h : Tendsto (fun M : ℕ => target*M) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop target_pos
  filter_upwards [eventually_gt_atTop (0:ℕ),
    h.eventually (eventually_ge_atTop 1)] with M hm hx
  exact ⟨Nat.sub_pos_of_lt (order_lt hm), Nat.floor_pos.mpr hx,
    Nat.sub_add_cancel (order_lt hm).le⟩

/-- The rounded share converges to the continuous maximizer. -/
theorem rounded_limit :
    Tendsto (fun M => fraction (startAt M) (orderAt M)) atTop (𝓝 target) := by
  refine ((tendsto_nat_floor_mul_div_atTop target_pos.le).comp
    tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [rounded] with M hM
  rw [fraction, hM.2.2]
  rfl

/-- The rounded integer pair has asymptotic ratio √2. -/
theorem ratio_limit :
    Tendsto (fun M => (orderAt M : ℝ) / startAt M) atTop (𝓝 (√2)) := by
  have h := rounded_limit
  have ht : target / (1-target) = √2 := by
    rw [complement, target]
    field_simp
  rw [← ht]
  refine (h.div (tendsto_const_nhds.sub h) (sub_pos.mpr target_lt_one).ne').congr' ?_
  filter_upwards [rounded] with M hm
  have hs := Nat.cast_pos (α := ℝ) |>.mpr hm.1
  have he : 1 - fraction (startAt M) (orderAt M) =
      (startAt M:ℝ) / ((startAt M + orderAt M : ℕ) : ℝ) := by
    rw [fraction, Nat.cast_add]
    field_simp
    ring
  simp only [Pi.div_apply]
  rw [he, fraction, Nat.cast_add]
  field_simp

/-- The best rate is attained by an explicit pair at every sufficiently
large prescribed size, in the limit as that size grows. -/
theorem attain_integer (k : ℕ) :
    Tendsto (fun M => observed k (startAt M) (orderAt M)) atTop (𝓝 optimum) := by
  apply from_ratio k _ _ ratio_limit
  · filter_upwards [rounded] with M hM
    exact ⟨hM.1,hM.2.1⟩
  · refine tendsto_id.congr' ?_
    filter_upwards [rounded] with M hM
    exact hM.2.2.symm

end OddZeta.Kernel.Entropy

/-! ## Actual optimal allocations at each integer size (§2) -/

namespace OddZeta.Kernel.Entropy
open Filter Real Topology

/-- A sequence approaching the optimal entropy rate has only one possible limit. -/
theorem fraction_forced {x : ℕ → ℝ} (hx : ∀ᶠ n in atTop, x n ∈ Set.Icc 0 1)
    (hd : Tendsto (fun n => decay (x n)) atTop (𝓝 optimum)) :
    Tendsto x atTop (𝓝 target) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let s := Set.Icc (0:ℝ) 1 ∩ {a | ε ≤ dist a target}
  have hs : IsCompact s := isCompact_Icc.inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const))
  by_cases he : s.Nonempty
  · obtain ⟨a,ha,hbest⟩ := hs.exists_isMaxOn he decay_continuous.continuousOn
    have hne : a ≠ target := by
      intro e
      have ht : ε ≤ dist a target := ha.2
      rw [e, dist_self] at ht
      exact hε.not_ge ht
    have ht := strict ha.1.1 ha.1.2 hne
    filter_upwards [hx, hd.eventually (lt_mem_nhds ht)] with n hn hm
    exact lt_of_not_ge (fun h => hm.not_ge (hbest (show x n ∈ s from ⟨hn,h⟩)))
  · filter_upwards [hx] with n hn
    exact lt_of_not_ge (fun h => he ⟨x n,hn,h⟩)

/-- Asymptotic optimality of actual approximations is equivalent to the ratio limit. -/
theorem optimal_iff (k : ℕ) {u r : ℕ → ℕ}
    (hp : ∀ᶠ n in atTop, 0 < u n ∧ 0 < r n)
    (hm : Tendsto (fun n => u n + r n) atTop atTop) :
    Tendsto (fun n => observed k (u n) (r n)) atTop (𝓝 optimum) ↔
      Tendsto (fun n => (r n : ℝ) / u n) atTop (𝓝 (√2)) := by
  refine ⟨?_, from_ratio k hp hm⟩
  intro ho
  have h₀ := (loss_limit k).comp hm
  have hd : Tendsto (fun n => decay (fraction (u n) (r n))) atTop (𝓝 optimum) := by
    have hl := ho.sub h₀
    have hh := ho.add h₀
    rw [sub_zero] at hl
    rw [add_zero] at hh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh
    · filter_upwards [hp] with n hn
      simp only [Function.comp_apply]
      linarith only [(abs_le.mp (observed_error k hn.1 hn.2)).2]
    · filter_upwards [hp] with n hn
      simp only [Function.comp_apply]
      linarith only [(abs_le.mp (observed_error k hn.1 hn.2)).1]
  have hf : Tendsto (fun n => fraction (u n) (r n)) atTop (𝓝 target) := by
    apply fraction_forced _ hd
    filter_upwards [hp] with n hn
    unfold fraction
    exact ⟨by positivity, (div_le_one (by have := hn.1; positivity)).mpr
      (Nat.cast_le.mpr (by omega))⟩
  have ht : target / (1-target) = √2 := by rw [complement,target]; field_simp
  rw [← ht]
  refine (hf.div (tendsto_const_nhds.sub hf) (sub_pos.mpr target_lt_one).ne').congr' ?_
  filter_upwards [hp] with n hn
  have hs := Nat.cast_pos (α := ℝ) |>.mpr hn.1
  simp only [Pi.div_apply, fraction, Nat.cast_add]
  field_simp
  rw [add_sub_cancel_right]
  field_simp

/-- A maximizing order among all positive splits of M. -/
def Best (k M r : ℕ) : Prop :=
  0 < r ∧ r < M ∧ ∀ i : ℕ, 0 < i → i < M →
    observed k (M-i) i ≤ observed k (M-r) r

/-- At each size at least two the maximum is attained. -/
theorem best_exists (k : ℕ) {M : ℕ} (h : 1 < M) : ∃ r, Best k M r := by
  obtain ⟨r,hr,hb⟩ := Finset.exists_max_image (Finset.Ico 1 M)
    (fun i => observed k (M-i) i) (Finset.nonempty_Ico.mpr h)
  exact ⟨r,(Finset.mem_Ico.mp hr).1,(Finset.mem_Ico.mp hr).2,
    fun i hi hm => hb i (Finset.mem_Ico.mpr ⟨hi,hm⟩)⟩

/-- The actual maximum converges to the claimed exponential rate.
Every maximizing choice has convolution order over start tending to √2. -/
theorem best_limit (k : ℕ) {r : ℕ → ℕ} (h : ∀ᶠ M in atTop, Best k M (r M)) :
    Tendsto (fun M => observed k (M-r M) (r M)) atTop (𝓝 optimum) ∧
    Tendsto (fun M => (r M:ℝ)/(M-r M:ℕ)) atTop (𝓝 (√2)) := by
  have hp : ∀ᶠ M in atTop, 0 < M-r M ∧ 0 < r M := by
    filter_upwards [h] with M hM
    exact ⟨Nat.sub_pos_of_lt hM.2.1,hM.1⟩
  have hm : Tendsto (fun M => M-r M + r M) atTop atTop := by
    refine tendsto_id.congr' ?_
    filter_upwards [h] with M hM
    exact (Nat.sub_add_cancel hM.2.1.le).symm
  have ho : Tendsto (fun M => observed k (M-r M) (r M)) atTop (𝓝 optimum) := by
    have hh := (tendsto_const_nhds (x := optimum)).add ((loss_limit k).comp hm)
    rw [add_zero] at hh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (attain_integer k) hh
    · filter_upwards [h, rounded, eventually_gt_atTop 0] with M hM hx h₀
      exact hM.2.2 _ hx.2.1 (order_lt h₀)
    · filter_upwards [hp] with M hM
      exact observed_le k hM.1 hM.2
  exact ⟨ho, (optimal_iff k (u := fun M => M-r M) (r := r) hp hm).mp ho⟩

end OddZeta.Kernel.Entropy

#lint+ docBlameThm
