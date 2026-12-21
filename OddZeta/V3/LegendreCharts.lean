module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreBranch
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreCharts · v3.0.0

At each finite branch point an explicit local parameter cancels the
apparent pole of every differential.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms.Chart

open Filter Topology Set

variable {m t v z u c : ℂ}


/-- Regularity in a local parameter. Values at the center are immaterial. -/
def Regular (f : ℂ → ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ f =ᶠ[𝓝[≠] 0] g

/-- The pulled-back coefficients are regular for all three kinds. -/
def RegularTriple (m t v : ℂ) (x dx y : ℂ → ℂ) : Prop :=
  Regular (fun z => dx z * (1/(2*y z))) ∧
  Regular (fun z => dx z * ((1-m*x z)*(1/(2*y z)))) ∧
  Regular (fun z => dx z * coeff m t v (x z) (y z))

/-- Regularity of all three forms follows once the pullback of the
first form is regular and the extra denominator is a unit. -/
theorem regular_triple {x dx y : ℂ → ℂ} (hx : AnalyticAt ℂ x 0)
    (ho : Regular (fun z => dx z * (1/(2*y z))))
    (hd : 1-m*t*x 0 ≠ 0) (v : ℂ) : RegularTriple m t v x dx y := by
  refine ⟨ho,?_⟩
  obtain ⟨g,hg,he⟩ := ho
  constructor
  · refine ⟨fun z => (1-m*x z)*g z,(analyticAt_const.sub (analyticAt_const.mul hx) :
      AnalyticAt ℂ (fun z => 1-m*x z) 0).mul hg,?_⟩
    filter_upwards [he] with z hz
    rw [← hz]
    ring
  refine ⟨fun z => (2*v/t)*(g z/(1-m*t*x z)),
    analyticAt_const.mul (hg.div (analyticAt_const.sub (analyticAt_const.mul hx)) hd),?_⟩
  filter_upwards [he] with z hz
  dsimp only [coeff] at hz ⊢
  rw [← hz]
  ring

/-- The cubic, divided by z² in the chart x = c + z². -/
def quotient (m c z : ℂ) : ℂ :=
  1 - 2*(1+m)*c + 3*m*c^2 + (3*m*c-1-m)*z^2 + m*z^4

/-- Exact polynomial identity at a branch point. -/
theorem quotient_eq (hc : cubic m c = 0) (z : ℂ) :
    cubic m (c+z^2) = z^2 * quotient m c z := by
  calc
    _ = cubic m c + z^2 * quotient m c z := by unfold cubic quotient; ring
    _ = _ := by rw [hc,zero_add]

/-- All three finite branch points are simple for m ≠ 0,1. -/
theorem quotient_unit (hm : m ≠ 0) (hn : m ≠ 1) (hc : cubic m c = 0) :
    quotient m c 0 ≠ 0 := by
  simp only [cubic,mul_eq_zero,sub_eq_zero] at hc
  rcases hc with (rfl|rfl)|he
  · norm_num [quotient]
  · simpa [quotient,show (1:ℂ)-2*(1+m)+3*m = m-1 by ring] using sub_ne_zero.mpr hn
  have hx : c = m⁻¹ := by
    rw [← one_div,eq_div_iff hm,mul_comm,← he]
  have h : quotient m c 0 = (1-m)/m := by
    rw [hx,quotient]
    field_simp
    ring
  rw [h]
  exact div_ne_zero (sub_ne_zero.mpr hn.symm) hm

/-- A nonvanishing analytic square root exists at any point where
the given analytic function is nonzero. -/
theorem exists_branch {f : ℂ → ℂ} (ha : AnalyticAt ℂ f c) (h : f c ≠ 0) :
    ∃ w : ℂ → ℂ, AnalyticAt ℂ w c ∧ w c ≠ 0 ∧ ∀ z, w z ^ 2 = f z := by
  let u := f c ^ ((2:ℂ)⁻¹)
  have he : f c = u^2 := (Complex.cpow_ofNat_inv_pow _ _).symm
  have hu : u ≠ 0 := fun hz => h (by rw [he,hz]; norm_num)
  exact ⟨branch f u,branch_analytic hu he ha,by rw [branch_eq hu he]; exact hu,branch_sq f hu⟩

/-- At a simple branch point the derivative 2z cancels the factor z
in y, simultaneously for the three differentials. -/
theorem ramified (hm : m ≠ 0) (hn : m ≠ 1) (ht : t ≠ 0) (hv : v ≠ 0)
    (he : v^2 = cubic m t) (hc : cubic m c = 0) :
    ∃ w : ℂ → ℂ, AnalyticAt ℂ w 0 ∧ w 0 ≠ 0 ∧
      (∀ z, (z*w z)^2 = cubic m (c+z^2)) ∧
      (∀ z : ℂ, HasDerivAt (fun a => c+a^2) (2*z) z) ∧
      RegularTriple m t v (fun z => c+z^2) (fun z => 2*z) (fun z => z*w z) := by
  obtain ⟨w,ha,hw,hs⟩ := exists_branch
    (show AnalyticAt ℂ (quotient m c) 0 by unfold quotient; fun_prop)
    (quotient_unit hm hn hc)
  refine ⟨w,ha,hw,fun z => ?_,fun z => ?_,?_⟩
  · rw [mul_pow,hs,quotient_eq hc]
  · simpa using! ((hasDerivAt_id' z).pow 2).const_add c
  have hd : c ≠ poleX m t := by
    intro eq
    rw [eq,pole_sq hm ht he] at hc
    exact (pow_ne_zero _ (pole_ne_zero hm ht hv)) hc
  apply regular_triple (by fun_prop) _ (by simpa using denom_ne_zero hm ht hd)
  refine ⟨fun z => 1 / w z,analyticAt_const.div ha hw,?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  have h : z ≠ 0 := hz
  by_cases hwz : w z = 0
  · simp [hwz]
  field_simp


end OddZeta.V3.Legendre.Forms.Chart

#lint+ docBlameThm
