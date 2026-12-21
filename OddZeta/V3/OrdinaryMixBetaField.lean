module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixBetaChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixBetaField · v3.0.0

Actual compact and rotated Euler paths, including complete endpoints,
on one explicit quadratic cover of the affine line.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace BetaChart

open Real Set Cover Beta Beta.Euler

variable {q : ℕ} {r s t : ℝ}

/-- Substitution works for real and complex integrals. Endpoint values of
the transformed integrand are immaterial. -/
theorem substitute {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hr : r ∈ Icc (0:ℝ) 1) (f g : ℝ → V)
    (he : ∀ u ∈ Ioo (0:ℝ) 1, speed r u • f (arg r u) = g u) :
    (∫ x in (0:ℝ)..arg r 1, f x) = ∫ u in (0:ℝ)..1, g u := by
  have hc : Continuous (arg r) :=
    continuous_iff_continuousAt.mpr fun u => (arg_deriv r u).continuousAt
  have hp (u : ℝ) (hu : u ∈ Ioo (min (0:ℝ) 1) (max (0:ℝ) 1)) : 0 ≤ speed r u :=
    speed_nonneg hr (by simpa only [min_eq_left zero_le_one,max_eq_right zero_le_one] using hu)
  have h := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g := f) hc.continuousOn
    (fun u _ => arg_deriv r u) hp
  rw [show arg r 0 = 0 by simp [arg]] at h
  rw [← h]
  exact intervalIntegral.integral_congr_Ioo_of_le zero_le_one (fun u hu => he u hu)

/-- Every first-kind or second-kind Euler entry at an algebraic endpoint,
including complete paths, belongs to the original curve-period field. -/
theorem I_mem (a : Slot q) (hs : s ∈ Icc (0:ℝ) 1) (ha : (s:ℂ) ∈ AlgNumbers) :
    (I a s:ℂ) ∈ curvePeriodField := by
  let r := endpoint s
  obtain ⟨hr,he⟩ := endpoint_spec hs
  change r ∈ Icc (0:ℝ) 1 at hr
  change arg r 1 = s at he
  have h₀ := endpoint_alg hs ha
  have hq := level_pos a
  let Q := fun u => 2*r*arg r u ^ a.val
  have hp : RealPoly Q :=
    ((RealPoly.const (a := 2) (by norm_num)).mul (RealPoly.const h₀)).mul
      ((arg_poly h₀).pow _)
  have hv := substitute hr (first a) (fun u => Q u / (√(geo q r u) * 1)) (by
    intro u hu
    have h : 0 < 1-r*u :=
      sub_pos.mpr ((mul_le_of_le_one_left hu.1.le hr.2).trans_lt hu.2)
    have hg := geo_pos hq hr (Ioo_subset_Icc_self hu)
    change 2*r*(1-r*u) * (arg r u ^ a.val / Y q (arg r u)) = _
    rw [pull_Y hq hr hu]
    unfold Q
    field_simp)
  rw [he] at hv
  rw [I,hv]
  exact sqrt_real (geo_poly h₀ q) RealPoly.one hp
    (fun _ hu => geo_pos hq hr hu) (fun _ _ => one_ne_zero)

/-- Every rotated Euler pole integral, including the negative real rotation
at an even level, is a curve period. The second argument of the pole
pair is in the open unit interval. -/
theorem J_mem (a : Slot q) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1)
    (has : (s:ℂ) ∈ AlgNumbers) (hat : (t:ℂ) ∈ AlgNumbers) :
    J a s t ∈ curvePeriodField := by
  let r := endpoint s
  obtain ⟨hr,he⟩ := endpoint_spec hs
  change r ∈ Icc (0:ℝ) 1 at hr
  change arg r 1 = s at he
  have h₀ := endpoint_alg hs has
  have hq := level_pos a
  let Q := fun _ : ℝ => 2*(r:ℂ)*(Y q t:ℂ)
  let E := fun u => (arg r u:ℂ) - root a*t
  have hQ : Poly Q := Poly.const (AlgNumbers.mul_mem
    (AlgNumbers.mul_mem (by norm_num) h₀) (Y_mem hq (Ioo_subset_Ico_self ht) hat))
  have hE : Poly E :=
    Poly.sub (arg_poly h₀) (Poly.const (AlgNumbers.mul_mem (root_mem a) hat))
  have hn (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : E u ≠ 0 :=
    no_pole a (arg_nonneg hr hu) ht.1
  have hv := substitute hr (polar a t)
    (fun u => Q u / ((√(geo q r u):ℂ) * E u)) (by
      intro u hu
      have h : 0 < 1-r*u :=
        sub_pos.mpr ((mul_le_of_le_one_left hu.1.le hr.2).trans_lt hu.2)
      have h' := Complex.ofReal_ne_zero.mpr h.ne'
      have hg := Complex.ofReal_ne_zero.mpr
        (sqrt_pos.mpr (geo_pos hq hr (Ioo_subset_Icc_self hu))).ne'
      have hn' := hn u (Ioo_subset_Icc_self hu)
      rw [Complex.real_smul,polar,pull_Y hq hr hu,speed,
        Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_ofNat]
      change 2*(r:ℂ)*((1-r*u:ℝ):ℂ)*((Y q t:ℂ)/(E u*(_*_))) = _
      unfold Q
      field_simp)
  rw [he] at hv
  rw [J,hv]
  exact sqrt_mem (geo_poly h₀ q) hE hQ (fun _ hu => geo_pos hq hr hu) hn

end BetaChart

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
