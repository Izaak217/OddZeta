module

import Batteries.Tactic.Lint
public import OddZeta.LocalApplications
public import OddZeta.CoefficientBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # OddZeta.WitnessPhase · v0.3.1

Rational substitution in §9.1. A direct comparison of binomial coefficients
controls the prescribed scaling for every starting ratio, before rounding.
The integer P in the comparison row must strictly exceed A = B − 1.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Witness

open Asym Curve Approx Kernel Filter Finset
open scoped Topology

/-- The ratio of binomial coefficients on two rays decays geometrically.
The product proof works at every positive order. -/
theorem choose_comparison {A P : ℕ} (hAP : A < P) (n : ℕ) :
    ((A*n+n).choose n : ℝ) ≤ (((A:ℝ)+1)/(P+1))^n * ((P*n+n).choose n : ℝ) := by
  let r := ((A:ℝ)+1)/(P+1)
  have h : (↑((A*n+1).ascFactorial n) : ℝ) ≤ r^n * ↑((P*n+1).ascFactorial n) := by
    rw [Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_prod_range,
      Nat.cast_prod, Nat.cast_prod, ← card_range n, ← prod_const, card_range,
      ← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i hi => ?_)
    have hu : (i:ℝ)+1 ≤ n := by exact_mod_cast mem_range.mp hi
    have hl : (A:ℝ) ≤ P := by exact_mod_cast hAP.le
    unfold r
    push_cast
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, Nat.cast_mul, mul_left_comm (r^n)] at h
  exact le_of_mul_le_mul_left h (Nat.cast_pos.mpr n.factorial_pos)

/-- Polynomial growth times a geometric factor is smaller than any fixed
inverse power. -/
theorem polynomial_geometric {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (m d : ℕ) :
    Err d (fun n => (n:ℝ)^m * r^n) := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one (d+m) hr hr'
  apply Asymptotics.IsBigO.of_bound'
  filter_upwards [h.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    eventually_gt_atTop (0:ℕ)] with n he hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (n:ℝ)^m*r^n by positivity),
    abs_of_nonneg (show 0 ≤ eps n^d by unfold eps; positivity)]
  rw [eps, div_pow 1 (n:ℝ) d, one_pow, le_div_iff₀ (by positivity), mul_comm,
    ← mul_assoc, ← pow_add]
  exact le_of_lt he

/-- The signed multiplier is exactly the rational factor used to pass
from a zeta value to the polynomial coordinate. -/
def signedGrid (A n : ℕ) : ℚ :=
  Z n * ((A:ℚ)*n * (A*n+n).choose n)^4

/-- The phase on the grid with initial start A n and delay e. -/
def ray (k A n e : ℕ) : ℝ :=
  (signedGrid A n : ℝ) * (zetaReal (k+3) - R k (A*n+e) n)

/-- Rational trial phase with the zeta value replaced by the comparison row. -/
def rayTrial (k A P n : ℕ) : ℚ :=
  signedGrid A n * (R k (P*n) n - R k (A*n) n)

/-- Identification of the signed grid on the original diagonal. -/
theorem signedGrid_one (n : ℕ) :
    (signedGrid 1 n : ℝ) = (-1:ℝ)^n * gridSize n := by
  rw [signedGrid, one_mul, ← two_mul, ← Nat.centralBinom_eq_two_mul_choose, gridSize_real, Z]
  push_cast
  ring

/-- The A = 1 specialization includes all shifts of the original grid. -/
theorem ray_one (k n e : ℕ) : ray k 1 n e = gridPhase k e n := by
  rw [ray, signedGrid_one, one_mul, gridPhase]

/-- Cancellation of the central binomial coefficient is exact and keeps
the whole fourth power of the initial normalization. -/
theorem ray_difference (k A : ℕ) {P n : ℕ} (hP : 0 < P) (hn : 0 < n) :
    ray k A n 0 - (rayTrial k A P n : ℝ) =
      ((A:ℝ)*n * (A*n+n).choose n)^4 * J k (P*n) n := by
  simp only [ray, rayTrial, Rat.cast_mul, Rat.cast_sub, Nat.add_zero]
  rw [← mul_sub,
    sub_sub_sub_cancel_right, signedGrid, Rat.cast_mul, rectangle k n (Nat.mul_pos hP hn)]
  push_cast
  ring

/-- The same floor and nearest integer are obtained from any rational
surrogate with an error of order two, under the coordinate subspace theorem. -/
theorem eventual_round (C : CoordinateSubspace) {u : ℕ → ℝ} {v : ℕ → ℚ}
    {α β γ : ℝ} (h : PhaseData u α β γ)
    (hv : Err 2 (fun n => u n - (v n : ℝ))) :
    ∀ᶠ n : ℕ in atTop, ⌊u n⌋ = ⌊v n⌋ ∧ round (u n) = round (v n) ∧ round (v n) ≠ 0 := by
  have hs : ((-(1/2):ℝ):ℂ) ∈ curvePeriodField := by
    push_cast
    exact curvePeriodField.neg_mem (curvePeriodField.div_mem (by simp) (by simp))
  have hhalf : (0:ℝ) < 1/2 := by norm_num
  filter_upwards [below_threshold (x := u) (y := fun n => (v n : ℝ)) hv,
    h.lower C hhalf, (h.shift hs).lower C hhalf, h.round_ne_zero] with n hr ha hb hz
  have he : round (u n) = round (v n) := by
    rw [← Rat.round_cast (α := ℝ), round_eq, round_eq]
    apply same_floor
    rw [add_sub_add_right_eq_sub]
    rw [sub_neg_eq_add] at hb
    exact hr.trans hb
  refine ⟨?_,he,he ▸ hz⟩
  rw [← Rat.floor_cast (α := ℝ)]
  exact same_floor (hr.trans ha)

/-- For the genuine rational comparison row the scaled error decays faster
than every inverse power. No entropy asymptotics or independence are needed. -/
theorem ray_error (k d : ℕ) {A P : ℕ} (hAP : A < P) :
    Err d (fun n => ray k A n 0 - (rayTrial k A P n : ℝ)) := by
  let r := ((A:ℝ)+1)/(P+1)
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r < 1 := (div_lt_one (by positivity : 0 < (P:ℝ)+1)).mpr
    (add_lt_add_left (by exact_mod_cast hAP : (A:ℝ) < P) 1)
  let c := (A:ℝ)^4 * (3*4^k*((P:ℝ)+1)^(k+1) * zetaReal 3) / (scale k : ℝ)
  refine ((polynomial_geometric (pow_nonneg hr 4)
    (pow_lt_one₀ hr hr' (by decide : (4:ℕ) ≠ 0)) (4+(k+1)) d).scale c).dom ?_
  intro n hn
  have hP : 0 < P := Nat.zero_lt_of_lt hAP
  have hu := Nat.mul_pos hP hn
  have hj := J_pos k n hu
  have ht := (Entropy.normalized k hu hn).2
  have hs : 0 < (scale k:ℝ) := Rat.cast_pos.mpr (scale_pos _)
  have hc := choose_comparison hAP n
  change ((A*n+n).choose n:ℝ) ≤ r^n * ((P*n+n).choose n:ℝ) at hc
  rw [ray_difference _ _ hP hn, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((A:ℝ)*n * (r^n * ((P*n+n).choose n:ℝ)))^4 * J k (P*n) n := by gcongr
    _ = ((A:ℝ)*n * r^n)^4 / (scale k:ℝ) *
          (Entropy.weight k (P*n) n * J k (P*n) n) := by
        unfold Entropy.weight
        field_simp
    _ ≤ ((A:ℝ)*n * r^n)^4 / (scale k:ℝ) *
          (3*4^k*((P*n+n:ℕ):ℝ)^(k+1)*zetaReal 3) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by
      unfold c
      rw [Nat.cast_add, Nat.cast_mul, show (P:ℝ)*n+n = (P+1:ℝ)*n by ring,
        mul_pow ((P:ℝ)+1), pow_add (n:ℝ) 4, ← pow_mul r 4 n, Nat.mul_comm 4 n, pow_mul]
      ring

/-- The signed factor on the original ray dominates n/2. -/
theorem index_le_signed (n : ℕ) : (n:ℝ) ≤ 2*|(signedGrid 1 n:ℝ)| := by
  rw [signedGrid_one, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg _), gridSize_real]
  have h : (1:ℝ) ≤ n.centralBinom := by exact_mod_cast Nat.centralBinom_pos n
  have h' : (1:ℝ) ≤ (n.centralBinom:ℝ)^5 := one_le_pow₀ h
  have hn : (n:ℝ) ≤ (n:ℝ)^4 := by exact_mod_cast Nat.le_self_pow (by decide : 4 ≠ 0) n
  linarith only [hn, mul_le_mul_of_nonneg_left h' (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 4)]

/-- The same comparison row works for ordinary coordinates, including
the third zeta value when k = 0. -/
theorem ordinary_error (k d : ℕ) {P : ℕ} (hP : 1 < P) :
    Err d (fun n => (n:ℝ)*zetaReal (k+3) - ((n * R k (P*n) n : ℚ) : ℝ)) := by
  apply Asymptotics.IsBigO.trans _ ((ray_error k d hP).scale 2)
  apply Asymptotics.IsBigO.of_norm_eventuallyLE
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hj := J_pos k n (Nat.mul_pos (Nat.zero_lt_of_lt hP) hn)
  have hd : 0 ≤ ray k 1 n 0 - (rayTrial k 1 P n : ℝ) := by
    rw [ray_difference _ _ (Nat.zero_lt_of_lt hP) hn]
    positivity
  rw [← abs_of_nonneg hd]
  simp only [ray, rayTrial, Nat.add_zero, Rat.cast_mul, Rat.cast_natCast, Rat.cast_sub,
    ← mul_sub, sub_sub_sub_cancel_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg
    (Nat.cast_nonneg (α := ℝ) n)]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (index_le_signed n) (abs_nonneg _)

/-- Rounding of all initial rays from the prescribed substitution follows
from the individual phase hypothesis. -/
theorem ray_round (C : CoordinateSubspace) {k A P : ℕ} (hAP : A < P)
    {α β γ : ℝ} (h : PhaseData (fun n => ray k A n 0) α β γ) :
    ∀ᶠ n : ℕ in atTop, ⌊ray k A n 0⌋ = ⌊rayTrial k A P n⌋ ∧
      round (ray k A n 0) = round (rayTrial k A P n) ∧ round (rayTrial k A P n) ≠ 0 :=
  eventual_round C h (ray_error k 2 hAP)

/-- On the original grid the only external hypothesis for the rational
selection step is the coordinate subspace theorem. -/
theorem diagonal_round (C : CoordinateSubspace) {k P : ℕ} (hk : 0 < k) (hP : 1 < P) :
    ∀ᶠ n : ℕ in atTop, ⌊gridPhase k 0 n⌋ = ⌊rayTrial k 1 P n⌋ ∧
      round (gridPhase k 0 n) = round (rayTrial k 1 P n) ∧ round (rayTrial k 1 P n) ≠ 0 := by
  refine eventual_round C (grid_data LogTwo.transcendental hk) ?_
  simpa only [ray_one] using ray_error k 2 hP

end OddZeta.Witness
end

#lint+ docBlameThm
