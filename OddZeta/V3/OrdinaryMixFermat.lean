module

import Batteries.Tactic.Lint
public import OddZeta.V3.IncompleteBetaFermat
public import OddZeta.V3.OrdinaryMixRadical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixFermat · v3.0.0

The Fermat path for an incomplete beta value lies on the principal
open of the affine curve where its second coordinate is nonzero.
The proof retains every positive first numerator and every nonnegative
second numerator, including the logarithmic case.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.IncompleteBeta

open Filter Finset Curve Topology Asym Approx Witness

open Real Set OrdinaryMix.Cover

variable {q m : ℕ} {s : ℝ}

/-- Write an arbitrary rational exponent as a polynomial numerator
divided by a nonnegative integral power of the positive q-th root. -/
theorem fermat_exponent (hq : 0 < q) (n : ℕ) {x : ℝ} (hx : 0 < x) :
    x^((n:ℝ)/q-1) = x^n/(x^((q:ℝ)⁻¹))^(q*(n+1)-n) := by
  have hn : n ≤ q*(n+1) :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hq)
  rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_natCast x n,
    ← Real.rpow_sub hx,Nat.cast_sub hn,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  congr 1
  field_simp
  ring

/-- The open positive path has algebraic endpoints, and the entire
rational differential is regular on the displayed open cover. -/
theorem fermat_mem (hq : 0 < q) (hm : 0 < m) (n : ℕ)
    (hs : s ∈ Ioo (0:ℝ) 1) (ha : (s:ℂ) ∈ AlgNumbers) :
    (fermat q m n s:ℂ) ∈ curvePeriodField := by
  let P := fun t : ℝ => 1-(s*t)^q
  let Q := fun t : ℝ => (q:ℝ)*s^m*t^(m-1)*P t^n
  have hP : RealPoly P :=
    RealPoly.one.sub (((RealPoly.const ha).mul RealPoly.param).pow q)
  have hc : RealPoly (fun _ : ℝ => (q:ℝ)) :=
    RealPoly.const (by rw [Complex.ofReal_natCast]; exact natCast_mem _ _)
  have hQ : RealPoly Q := ((hc.mul ((RealPoly.const ha).pow m)).mul
    (RealPoly.param.pow (m-1))).mul (hP.pow n)
  have hp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 0 < P t :=
    sub_pos.mpr (pow_lt_one₀ (mul_nonneg hs.1.le ht.1)
      ((mul_le_of_le_one_right hs.1.le ht.2).trans_lt hs.2) hq.ne')
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fermatDensity q m n) s
  rw [mul_zero,mul_one,smul_eq_mul,← intervalIntegral.integral_const_mul] at h
  rw [fermat,← h]
  convert OrdinaryMix.Cover.radical hP hQ hp hq (q*(n+1)-n) using 2
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  change s*((q:ℝ)*(s*t)^(m-1)*P t^((n:ℝ)/q-1)) =
    (q:ℝ)*s^m*t^(m-1)*P t^n/(P t^((q:ℝ)⁻¹))^(q*(n+1)-n)
  rw [fermat_exponent hq n (hp t ht),mul_pow,
    show s^m = s^(m-1)*s by rw [← pow_succ,Nat.sub_add_cancel hm]]
  ring

end OddZeta.V3.IncompleteBeta
end

#lint+ docBlameThm
