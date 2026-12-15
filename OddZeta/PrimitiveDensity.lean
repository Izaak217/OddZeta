module

import Batteries.Tactic.Lint
public import OddZeta.PrimitiveLinear
public import OddZeta.PrimitiveCount
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PrimitiveDensity · v0.3.1

The masked Möbius series in arbitrary dimension and its sharp truncation error (§8.2).
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Primitive

open Filter Finset Curve Approx
open scoped Topology

open Curve.Plane ArithmeticFunction

/-- Coefficient of the Möbius series in dimension d+1, excluding the primes in S. -/
def coeff (d B n : ℕ) : ℝ := Curve.Plane.weight B n / (n : ℝ)^(d+1)

/-- At zero the series coefficient vanishes. -/
@[simp] theorem coeff_zero (d B : ℕ) : coeff d B 0 = 0 := by simp [coeff]

/-- At one the series coefficient is one. -/
@[simp] theorem coeff_one (d B : ℕ) : coeff d B 1 = 1 := by simp [coeff, Curve.Plane.weight]

/-- A majorant independent of the excluded primes. -/
theorem coeff_le (d B n : ℕ) : |coeff d B n| ≤ 1 / (n : ℝ)^(d+1) := by
  rw [coeff, abs_div, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)^(d+1))]
  exact div_le_div_of_nonneg_right (Curve.Plane.weight_bound _ _) (by positivity)

/-- Absolute convergence for positive dimension. -/
theorem coeff_summable {d : ℕ} (hd : 0 < d) (B : ℕ) : Summable (coeff d B) :=
  (Real.summable_one_div_nat_pow.mpr (show 1 < d+1 by omega)).of_norm_bounded
    (fun g => (Real.norm_eq_abs _).trans_le (coeff_le d B g))

/-- The mask respects coprime multiplication. -/
theorem coeff_mul (d B : ℕ) {m n : ℕ} (h : m.Coprime n) :
    coeff d B (m*n) = coeff d B m * coeff d B n := by
  simp only [coeff,Curve.Plane.weight,Nat.coprime_mul_iff_left,
    isMultiplicative_moebius.map_mul_of_coprime h, Int.cast_mul, Nat.cast_mul, mul_pow]
  rw [div_mul_div_comm]
  split_ifs <;> first | rfl | simp
  all_goals tauto

/-- Euler factor of the masked series. -/
theorem coeff_factor (d : ℕ) (S : Finset Nat.Primes) (p : Nat.Primes) :
    ∑' e : ℕ, coeff d (primeBase S) (p.val ^ e) =
      if p ∈ S then 1 else 1 - 1 / (p.val : ℝ)^(d+1) := by
  rw [tsum_eq_sum (s := ({0,1} : Finset ℕ))]
  · simp [coeff,Curve.Plane.weight,moebius_apply_prime p.property,prime_coprime,sub_eq_add_neg]
    split <;> simp_all [neg_div]
  · intro e he
    simp only [mem_insert,mem_singleton,not_or] at he
    simp [coeff,Curve.Plane.weight,moebius_apply_prime_pow p.property he.1,he.2]

/-- Conditional density of primitive vectors once the exact parts are imposed. -/
def factor (d : ℕ) (S : Finset Nat.Primes) : ℝ :=
  ∏' p : Nat.Primes, if p ∈ S then 1 else 1 - 1 / (p.val : ℝ)^(d+1)

/-- The untruncated series is the product in Theorem 8.2. -/
theorem euler {d : ℕ} (hd : 0 < d) (S : Finset Nat.Primes) :
    factor d S = ∑' n, coeff d (primeBase S) n := by
  have ht := EulerProduct.eulerProduct_hasProd (coeff_one d (primeBase S))
    (fun {_ _} h => coeff_mul _ _ h) (coeff_summable hd _).norm (coeff_zero _ _)
  exact (ht.congr_fun (fun p => (coeff_factor d S p).symm)).tprod_eq

/-- For d ≥ 2 the density is bounded below uniformly, even as S varies. -/
theorem half_le {d : ℕ} (hd : 2 ≤ d) (S : Finset Nat.Primes) : 1/2 ≤ factor d S := by
  have hp : 0 < d := by omega
  have hs := coeff_summable hp (primeBase S)
  rw [euler hp S, ← hs.sum_add_tsum_nat_add 2, sum_range_succ, sum_range_one,
    coeff_zero, coeff_one, zero_add]
  have ht := (summable_nat_add_iff 2).mpr hs
  have h : |∑' n, coeff d (primeBase S) (n+2)| ≤ 1/2 := by
    apply le_of_tendsto ht.hasSum.tendsto_sum_nat.abs
    refine Eventually.of_forall (fun N => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (divisor_density_sum hd N))
    apply sum_le_sum
    intro j _
    simpa using coeff_le d (primeBase S) (j+2)
  linarith [(abs_le.mp h).1]

/-- Telescoping majorant for an arbitrary positive exponent. -/
theorem step {d : ℕ} (hd : 0 < d) (B n : ℕ) (hn : 0 < n) :
    |coeff d B (n+1)| ≤ -1 / ((n+1 : ℕ) : ℝ)^d - (-1 / (n : ℝ)^d) := by
  refine (coeff_le d B (n+1)).trans ?_
  push_cast
  let a : ℝ := n
  have ha : 0 < a := Nat.cast_pos.mpr hn
  change 1 / (a+1)^(d+1) ≤ -1 / (a+1)^d - -1 / a^d
  have hp : (a+1) * a^d ≤ a * (a+1)^d := by
    cases d with
    | zero => omega
    | succ k =>
      rw [pow_succ, pow_succ]
      have h := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ha.le (show a ≤ a+1 by linarith) k)
        (by positivity : 0 ≤ a*(a+1))
      linarith
  rw [pow_succ]
  field_simp
  nlinarith [show (0:ℝ) ≤ (a+1)^d by positivity]

/-- Truncation after G terms has uniform error at most G^(-d). -/
theorem series_tail {d : ℕ} (hd : 0 < d) (B : ℕ) {G : ℕ} (hG : 0 < G) :
    |(∑' g, coeff d B g) - ∑ g ∈ Icc 1 G, coeff d B g| ≤ 1 / (G : ℝ)^d := by
  have hi : Icc 1 G = Ico 1 (G+1) := by ext; simp
  have hs := coeff_summable hd B
  rw [hi, Finset.sum_Ico_eq_sub _ (by omega), Finset.sum_range_one, coeff_zero, sub_zero,
    ← hs.sum_add_tsum_nat_add (G+1), add_sub_cancel_left]
  have ht := (summable_nat_add_iff (G+1)).mpr hs
  apply le_of_tendsto ht.hasSum.tendsto_sum_nat.abs
  refine Eventually.of_forall (fun N => ?_)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let f : ℕ → ℝ := fun n => -1 / ((n+G : ℕ) : ℝ)^d
  calc
    _ ≤ ∑ i ∈ range N, (f (i+1) - f i) := by
      refine Finset.sum_le_sum ?_
      intro i _
      simpa only [f, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        step hd B (i+G) (by omega)
    _ = f N - f 0 := sum_range_sub f _
    _ ≤ _ := by
      simp only [f,zero_add,neg_div]
      linarith [show 0 ≤ 1 / ((N+G : ℕ) : ℝ)^d by positivity]

end OddZeta.Asym.Primitive
end

#lint+ docBlameThm
