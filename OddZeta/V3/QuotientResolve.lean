module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientVisible
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientResolve · v3.0.0

Visibility of the critical projections and exact recovery of the
two circular families from the tailored window.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window

open Polynomial Finset Filter Topology EulerWindow

variable {E : Subfield ℂ}

variable {s h : ℕ} {κ μ : ℚ}

/-- Rational truncations of all circle slots. -/
def slots (s M : ℕ) : Coord s → ℚ :=
  orbitVector 2 s (-1) (input ℚ s M)

/-- Every slot converges, including both conditionally convergent ones. -/
theorem slots_tendsto (s : ℕ) (i : Coord s) :
    Tendsto (fun M => (slots s M i : ℂ)) atTop (𝓝 (circleLimit s i)) := by
  apply (tendsto_pi_nhds.mp (circleVector_tendsto s) i).congr'
  filter_upwards with M
  have he := (moment_cast i.1.isLt i.2.isLt.le (-1) M).symm
  rw [Rat.cast_neg, Rat.cast_one] at he
  exact he

/-- A visible nonzero rational multiple determines its argument. -/
theorem unscale {q : ℚ} {a : ℂ} (hq : q ≠ 0) (ha : (q : ℂ) * a ∈ E) : a ∈ E := by
  have h : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  simpa only [inv_mul_cancel_left₀ h] using
    E.mul_mem (E.inv_mem (SubfieldClass.ratCast_mem E q)) ha

/-- The zeroth observation isolates π by a single rational division. -/
theorem measured_pi (hs : 0 < s) (hκ : κ ≠ 0)
    (hy : Visible E fun M => measured hs h κ μ 0 (slots s M)) : (Real.pi : ℂ) ∈ E := by
  simp only [measured_zero] at hy
  have h₀ := (slots_tendsto s (first hs)).const_mul (κ : ℂ)
  have hi : (κ : ℂ) * circleLimit s (first hs) ∈ E := by
    apply hy.mem
    simpa only [Rat.cast_mul] using h₀
  have hq : (κ / 4 : ℚ) ≠ 0 := div_ne_zero hκ (by norm_num)
  apply unscale hq
  simp only [circleLimit, first, Fin.val_zero, ite_true, show s - (s - 1) = 1 by omega,
    beta_one, Complex.ofReal_div, Complex.ofReal_ofNat] at hi
  convert hi using 1
  push_cast
  ring

/-- Every critical coordinate can be evaluated once π is in the field. -/
theorem critical_visible (hp : (Real.pi : ℂ) ∈ E) (i : Coord s) :
    Visible E fun M => critical ℚ s (slots s M) i := by
  obtain ⟨t, j⟩ := i
  by_cases ht : (s-1-j.val)%2 = t.val
  · have he : t = peak (s-j.val) := by
      apply Fin.ext
      unfold peak
      split
      · rename_i hn
        rw [Nat.even_iff] at hn
        rw [Fin.val_one]
        omega
      · rename_i hn
        rw [Nat.even_iff] at hn
        rw [Fin.val_zero]
        omega
    refine ⟨circleLimit s (t,j), ?_, ?_⟩
    · rw [he, peak_eq]
      exact E.mul_mem (SubfieldClass.ratCast_mem E _) (E.pow_mem hp _)
    simpa only [critical, LinearMap.pi_apply, ht, ite_true, LinearMap.proj_apply] using
      slots_tendsto s (t,j)
  refine ⟨0, E.zero_mem, ?_⟩
  simp only [critical, LinearMap.pi_apply, ht, ite_false, LinearMap.zero_apply, Rat.cast_zero]
  exact tendsto_const_nhds

/-- Recovery of both circle families from the s+1 filtered limits. -/
theorem resolve (hs : 0 < s) (hκ : κ ≠ 0)
    (L : (Coord s ⊕ Fin s → ℚ) →ₗ[ℚ] (Coord s → ℚ))
    (hl : ∀ v, L (encode hs h κ μ v) = v)
    (hy : ∀ j ≤ s, Visible E fun M => measured hs h κ μ j (slots s M)) :
    (Real.pi : ℂ) ∈ E ∧ ∀ i, circleLimit s i ∈ E := by
  have hp := measured_pi hs hκ (hy 0 (Nat.zero_le _))
  refine ⟨hp, fun i => ?_⟩
  have he : ∀ k, Visible E (fun M => encode hs h κ μ (slots s M) k) := by
    rintro (k|k)
    · exact critical_visible hp k
    · exact hy (k.val+1) k.isLt
  have hr := Visible.row ((project ℚ i).comp L)
    (x := fun M => encode hs h κ μ (slots s M)) he
  simp only [LinearMap.comp_apply, hl, project, LinearMap.proj_apply] at hr
  exact hr.mem (slots_tendsto s i)


end OddZeta.V3.Quotient.Window

#lint+ docBlameThm
