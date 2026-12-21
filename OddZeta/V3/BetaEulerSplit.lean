module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerSmooth
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerSplit · v3.0.0

Exact splitting of the normalized pole integral and the interior
formula for the mixed partial of the smooth term.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Euler

open Real Set MeasureTheory Filter Topology

variable {q : ℕ} {s t x y : ℝ} {ε z w : ℂ}


/-- Over the complex embedding, the difference of two squares is
exactly the geometric polynomial times the rotated displacement. -/
theorem square_difference (k : Slot q) (hx : x ∈ Ico (0:ℝ) 1)
    (ht : t ∈ Ico (0:ℝ) 1) :
    ((x:ℂ)-root k*t)*geo q (root k*t) x =
      ((Y q t:ℂ)-Y q x)*((Y q x:ℂ)+Y q t) := by
  rw [geo_eq,mul_pow,root_pow,one_mul,add_comm (Y q x:ℂ),mul_comm
    ((Y q t:ℂ)-Y q x),← sq_sub_sq,← Complex.ofReal_pow,← Complex.ofReal_pow,
    ← Complex.ofReal_pow,← Complex.ofReal_pow,Y_sq (level_pos k) ht,Y_sq (level_pos k) hx]
  push_cast
  ring

/-- The regular part agrees with the difference of the singular path
integrand and the logarithmic integrand. -/
theorem smooth_eq (k : Slot q) (hx : x ∈ Ico (0:ℝ) 1)
    (ht : t ∈ Ico (0:ℝ) 1) (h : (x:ℂ)-root k*t ≠ 0) :
    smooth k x t = ((Y q t:ℂ)-Y q x)/(((x:ℂ)-root k*t)*Y q x) := by
  have hy := Complex.ofReal_ne_zero.mpr (Y_pos (level_pos k) hx).ne'
  rw [smooth,div_eq_div_iff (denom_ne (level_pos k) hx ht) (mul_ne_zero h hy),denom]
  linear_combination (Y q x:ℂ) * square_difference k hx ht

/-- Exact split along the entire path with an interior second argument. -/
theorem split (k : Slot q) (hx : x ∈ Ico (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    polar k t x = basic k t x + smooth k x t := by
  have h := no_pole k hx.1 ht.1
  have hy := Complex.ofReal_ne_zero.mpr (Y_pos (level_pos k) hx).ne'
  rw [smooth_eq k hx ⟨ht.1.le,ht.2⟩ h,polar,basic]
  field_simp
  ring

/-- Exact integral split, with both parts separately integrable. -/
theorem split_integral (k : Slot q) (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    J k s t = (∫ x in 0..s, basic k t x) + remainder k s t := by
  rw [J,remainder,← intervalIntegral.integral_add (basic_integrable k hs ht.1)
    (smooth_integrable k hs ⟨ht.1.le,ht.2⟩)]
  exact intervalIntegral.integral_congr (fun _ hx => split k (interior hs hx) ht)

/-- The regular quotient agrees with a short rational expression for
the derivative in the interior. -/
theorem mixed_eq (k : Slot q) (hx : x ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) 1) :
    mixed k x t = ((rate q t:ℂ)*((x:ℂ)-root k*t) + root k*((Y q t:ℂ)-Y q x)) /
      ((Y q x:ℂ)*((x:ℂ)-root k*t)^2) := by
  have hx' : x ∈ Ico (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  have ht' : t ∈ Ico (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  have hy := Complex.ofReal_ne_zero.mpr (Y_pos (level_pos k) hx').ne'
  have h := no_pole k hx.1.le ht.1
  have hd : HasDerivAt (fun a : ℝ => (x:ℂ)-root k*a) (-root k) t := by
    simpa using! (hasDerivAt_const t (x:ℂ)).sub
      ((hasDerivAt_id' t).ofReal_comp.const_mul (root k))
  have he := ((Y_deriv (level_pos k) ht').ofReal_comp.sub_const (Y q x:ℂ)).fun_div
    (hd.mul_const (Y q x:ℂ)) (mul_ne_zero h hy)
  have hc : (fun z : ℝ => ((Y q z:ℂ)-Y q x)/(((x:ℂ)-root k*z)*Y q x)) =ᶠ[𝓝 t]
      smooth k x := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    exact (smooth_eq k hx' ⟨hy.1.le,hy.2⟩ (no_pole k hx.1.le hy.1)).symm
  rw [((smooth_deriv k hx' ht').congr_of_eventuallyEq hc).unique he]
  field_simp
  ring


end OddZeta.V3.Beta.Euler

#lint+ docBlameThm
