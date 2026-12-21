module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerOddFourier
public import OddZeta.V3.BetaEulerOddPrimitive
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerOddPolar · v3.0.0

The sum of the odd differentials is the pullback of the derivative
of the elementary logarithmic primitive.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Euler

open Real Set MeasureTheory Filter Topology

variable {q : ℕ} {s t x y : ℝ} {ε z w : ℂ}


open Finset

variable {m : ℕ}

/-- The common denominator of the odd poles combines to x^m+t^m. -/
theorem odd_factor (hq : 2*m = q) (k : Slot q) (hk : k ∈ oddRotations q) (z w : ℂ) :
    (w-root k*z)*geo m (root k*z) w = w^m+z^m := by
  rw [geo_eq,mul_pow,root_odd hq k hk,neg_one_mul,sub_neg_eq_add]

/-- The sum of odd differentials before integration. -/
theorem odd_polar (hq : 2*m = q) (hm : 0 < m) (ht : 0 < t)
    (hx : x ∈ Ico (0:ℝ) 1) :
    ∑ k ∈ oddRotations q, polar k t x =
      ((Y q t/((x^m+t^m)*Y q x) * ((m:ℝ)*x^(m-1)) : ℝ):ℂ) := by
  have hn : (x:ℂ)^m+(t:ℂ)^m ≠ 0 := by
    exact_mod_cast (add_pos_of_nonneg_of_pos (pow_nonneg hx.1 m)
      (pow_pos ht m)).ne'
  have hv := Complex.ofReal_ne_zero.mpr (Y_pos (by omega : 0 < q) hx).ne'
  push_cast
  rw [← odd_geo hq hm (t:ℂ) (x:ℂ),mul_sum]
  apply sum_congr rfl
  intro k hk
  have hf := no_pole k hx.1 ht
  rw [polar]
  field_simp
  linear_combination -(Y q t:ℂ) * odd_factor hq k hk (t:ℂ) (x:ℂ)

/-- The power substitution preserves the positive branch. -/
theorem Y_double (hq : 2*m = q) (x : ℝ) : Y 2 (x^m) = Y q x := by
  rw [Y,Y,← pow_mul,mul_comm m,hq]

/-- The substitution maps an interior argument to another interior argument. -/
theorem pow_interior (hm : 0 < m) (ht : t ∈ Ioo (0:ℝ) 1) : t^m ∈ Ioo (0:ℝ) 1 :=
  ⟨pow_pos ht.1 _,pow_lt_one₀ ht.1.le ht.2 hm.ne'⟩

/-- Differentiation under the power substitution computes all odd
directions at once. -/
theorem odd_polar_deriv (hq : 2*m = q) (hm : 0 < m) (ht : t ∈ Ioo (0:ℝ) 1)
    (hx : x ∈ Ico (0:ℝ) 1) :
    HasDerivAt (fun u => (oddPrimitive (t^m) (u^m):ℂ))
      (∑ k ∈ oddRotations q, polar k t x) x := by
  have h := (primitive_deriv (pow_interior hm ht) (show x^m ∈ Ico (0:ℝ) 1 from
    ⟨pow_nonneg hx.1 _,pow_lt_one₀ hx.1 hx.2 hm.ne'⟩)).comp (h := fun u : ℝ => u^m) x
      ((hasDerivAt_id' x).pow m)
  rw [odd_polar hq hm ht.1 hx]
  simpa only [mul_one,Y_double hq] using! h.ofReal_comp

/-- Evaluation between both endpoints of the pullback. -/
theorem odd_sum_integral (hq : 2*m = q) (hm : 0 < m)
    (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    ∑ k ∈ oddRotations q, J k s t =
      (oddPrimitive (t^m) (s^m):ℂ) - oddPrimitive (t^m) 0 := by
  have hi : ∀ k ∈ oddRotations q, IntervalIntegrable (polar k t) volume 0 s :=
    fun k _ => polar_integrable k hs ht.1
  have hj : IntervalIntegrable (fun x => ∑ k ∈ oddRotations q, polar k t x) volume 0 s := by
    have he : (fun x => ∑ k ∈ oddRotations q, polar k t x) =
        ∑ k ∈ oddRotations q, polar k t := by
      funext x
      exact (Finset.sum_apply x (oddRotations q) (fun k : Slot q => polar k t)).symm
    rw [he]
    exact IntervalIntegrable.sum (oddRotations q) hi
  unfold J
  rw [← intervalIntegral.integral_finsetSum (f := fun k => polar k t) hi,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun _ hx => odd_polar_deriv hq hm ht (interior hs hx)) hj,zero_pow hm.ne']


end OddZeta.V3.Beta.Euler

#lint+ docBlameThm
