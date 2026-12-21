module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixSquareChart
public import OddZeta.V3.LegendrePullback
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixLegendreField · v3.0.0

First-, second- and third-kind Legendre integrals over real algebraic
endpoints are actual curve periods, including both branch endpoints.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace SquareChart

open Real Set Legendre.Forms Cover

variable {m c d r s t : ℝ}

/-- The same substitution handles all rational factors needed for F, G and P. -/
theorem transform (hm : m < 1) (hd : d < 1) (hr : r ∈ Ioc (0:ℝ) 1) (c : ℝ) :
    (∫ x in (0:ℝ)..coord r, (1-c*x)/(1-d*x) * Legendre.Forms.omega m x) =
      ∫ t in (0:ℝ)..1, r*den c (r*t) /
        (√(den 0 (r*t) * den m (r*t)) * den d (r*t)) := by
  let u := fun t : ℝ => coord (r*t)
  let v := fun t : ℝ => speed (r*t)*r
  let f := fun x : ℝ => (1-c*x)/(1-d*x) * Legendre.Forms.omega m x
  let g := fun t : ℝ => r*den c (r*t) / (√(den 0 (r*t) * den m (r*t)) * den d (r*t))
  have hu (t : ℝ) : HasDerivAt u (v t) t := by
    have h := (coord_deriv (r*t)).comp t ((hasDerivAt_id' t).const_mul r)
    rw [mul_one] at h
    exact h
  have hrt {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) : r*t ∈ Ioo (0:ℝ) 1 :=
    ⟨mul_pos hr.1 ht.1,(mul_le_of_le_one_left ht.1.le hr.2).trans_lt ht.2⟩
  have hv (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : 0 ≤ v t :=
    (mul_pos (speed_pos (hrt ht)) hr.1).le
  have he (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : v t • f (u t) = g t := by
    have h := den_pos zero_lt_one (r*t)
    have h' := den_pos hd (r*t)
    have hm' := den_pos hm (r*t)
    rw [smul_eq_mul]
    unfold v f u g
    rw [one_sub,one_sub]
    calc
      _ = r * (den c (r*t)/den 0 (r*t) / (den d (r*t)/den 0 (r*t))) *
          (Legendre.Forms.omega m (coord (r*t)) * speed (r*t)) := by ring
      _ = _ := by rw [pull hm (hrt ht)]; field_simp
  have hc (a : ℝ) : Continuous (fun t => den a (r*t)) := by
    unfold den
    fun_prop
  have hg : Continuous g := (continuous_const.mul (hc c)).div
    (((hc 0).mul (hc m)).sqrt.mul (hc d))
    (fun _ => mul_ne_zero (sqrt_pos.mpr (mul_pos (den_pos zero_lt_one _) (den_pos hm _))).ne'
      (den_pos hd _).ne')
  have hh := (Legendre.Forms.substitute zero_le_one hu hv he hg).2
  have h₀ : u 0 = 0 := by simp [u,coord]
  have h₁ : u 1 = coord r := by simp [u]
  rw [h₀,h₁] at hh
  exact hh

/-- The polynomial denominator on the scaled segment. -/
theorem den_poly (ha : (m:ℂ) ∈ AlgNumbers) (hr : (r:ℂ) ∈ AlgNumbers) :
    RealPoly (fun t => den m (r*t)) := by
  have hu := (RealPoly.const hr).mul RealPoly.param
  exact ((RealPoly.one.sub hu).pow 2).add ((RealPoly.one.sub (RealPoly.const ha)).mul (hu.pow 2))

/-- A uniform algebraic chart for all three kinds, with both endpoints allowed. -/
theorem weighted_mem (hm : m < 1) (hd : d < 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ham : (m:ℂ) ∈ AlgNumbers) (hac : (c:ℂ) ∈ AlgNumbers)
    (had : (d:ℂ) ∈ AlgNumbers) (has : (s:ℂ) ∈ AlgNumbers) :
    (((∫ x in (0:ℝ)..s, (1-c*x)/(1-d*x) * Legendre.Forms.omega m x):ℝ):ℂ) ∈
      curvePeriodField := by
  rcases hs.1.eq_or_lt with h|h
  · rw [← h,intervalIntegral.integral_same,Complex.ofReal_zero]
    exact curvePeriodField.zero_mem
  obtain ⟨hr,he⟩ := endpoint_spec ⟨h,hs.2⟩
  have hra := endpoint_alg hs has
  have hi := transform hm hd hr c
  rw [he] at hi
  rw [hi]
  have h₀ : ((0:ℝ):ℂ) ∈ AlgNumbers := by simp
  exact sqrt_real ((den_poly h₀ hra).mul (den_poly ham hra)) (den_poly had hra)
    ((RealPoly.const hra).mul (den_poly hac hra))
    (fun _ _ => mul_pos (den_pos zero_lt_one _) (den_pos hm _))
    (fun _ _ => (den_pos hd _).ne')

/-- First-kind Legendre periods, complete or incomplete. -/
theorem first_mem (hm : m < 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ham : (m:ℂ) ∈ AlgNumbers) (has : (s:ℂ) ∈ AlgNumbers) :
    (F m s:ℂ) ∈ curvePeriodField := by
  simpa [F] using weighted_mem (c := 0) hm zero_lt_one hs ham (by simp) (by simp) has

/-- Second-kind Legendre periods, complete or incomplete. -/
theorem second_mem (hm : m < 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ham : (m:ℂ) ∈ AlgNumbers) (has : (s:ℂ) ∈ AlgNumbers) :
    (G m s:ℂ) ∈ curvePeriodField := by
  simpa [G,eta] using weighted_mem hm zero_lt_one hs ham ham (by simp) has

/-- Third-kind Legendre periods, including the normalized point array. -/
theorem third_mem (hm : m < 1) (ht : m*t < 1) (hs : s ∈ Icc (0:ℝ) 1)
    (ham : (m:ℂ) ∈ AlgNumbers) (hat : (t:ℂ) ∈ AlgNumbers) (has : (s:ℂ) ∈ AlgNumbers) :
    (P m s t:ℂ) ∈ curvePeriodField := by
  have hd : ((m*t:ℝ):ℂ) ∈ AlgNumbers := by
    rw [Complex.ofReal_mul]
    exact AlgNumbers.mul_mem ham hat
  simpa [P,third,div_eq_mul_inv,mul_comm] using weighted_mem
    (c := 0) hm ht hs ham (by simp) hd has

/-- Both complete values, directly in the field of (C). -/
theorem complete_mem (hm : m < 1) (ham : (m:ℂ) ∈ AlgNumbers) :
    (K m:ℂ) ∈ curvePeriodField ∧ (E m:ℂ) ∈ curvePeriodField :=
  ⟨first_mem hm ⟨zero_le_one,le_rfl⟩ ham (by simp),
    second_mem hm ⟨zero_le_one,le_rfl⟩ ham (by simp)⟩

/-- The particular complete integral of the four-coordinate example. -/
theorem third_example : (K (1/3):ℂ) ∈ curvePeriodField := by
  exact (complete_mem (m := 1/3) (by norm_num) (by
    rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    exact AlgNumbers.div_mem AlgNumbers.one_mem (by exact_mod_cast AlgNumbers.natCast_mem 3))).1

end SquareChart

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
