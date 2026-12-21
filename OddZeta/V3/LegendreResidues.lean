module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreBranch
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreResidues · v3.0.0

Simple Laurent principal parts on the two sheets and regularity
at all other affine nonbranch points.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms.Chart

open Filter Topology Set

variable {m t v z u c : ℂ}


/-- A Laurent decomposition with the indicated simple principal part. -/
def Simple (f : ℂ → ℂ) (c r : ℂ) : Prop :=
  r ≠ 0 ∧ ∃ g : ℂ → ℂ, AnalyticAt ℂ g c ∧
    ∀ᶠ z in 𝓝[≠] c, f z = r/(z-c) + g z

/-- Divide an analytic function by the local parameter and isolate the
constant term of the numerator exactly. -/
theorem simple_of_cancel {f g : ℂ → ℂ} {r : ℂ} (ha : AnalyticAt ℂ g c)
    (hr : r ≠ 0) (he : g c = r) (h : ∀ᶠ z in 𝓝[≠] c, (z-c)*f z = g z) :
    Simple f c r := by
  refine ⟨hr,dslope g c,ha.dslope c,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with z hz hn
  have hc : z ≠ c := hn
  rw [dslope_of_ne _ hc,slope_def_field,he,← hz]
  have hd := sub_ne_zero.mpr hc
  field_simp
  ring

/-- In a local sheet the simple residue is the ratio of the pole
ordinate to the value of that sheet. -/
theorem simple_at_pole (hm : m ≠ 0) (ht : t ≠ 0) (hv : v ≠ 0)
    {w : ℂ → ℂ} (ha : AnalyticAt ℂ w (poleX m t)) (hw : w (poleX m t) ≠ 0) :
    Simple (fun z => coeff m t v z (w z)) (poleX m t)
      (poleY m t v / w (poleX m t)) := by
  refine simple_of_cancel (analyticAt_const.div ha hw)
    (div_ne_zero (pole_ne_zero hm ht hv) hw) rfl ?_
  filter_upwards [self_mem_nhdsWithin,
    (ha.continuousAt.eventually_ne hw).filter_mono nhdsWithin_le_nhds] with z hz hwz
  exact cancel hm ht hz hwz

/-- On the two actual analytic sheets through the translated point and
its negative, the principal parts have signs +1 and −1 respectively. -/
theorem residues (hm : m ≠ 0) (ht : t ≠ 0) (hv : v ≠ 0) (he : v^2 = cubic m t) :
    Simple (fun z => coeff m t v z (branch (cubic m) (poleY m t v) z)) (poleX m t) 1 ∧
    Simple (fun z => coeff m t v z (branch (cubic m) (-poleY m t v) z)) (poleX m t) (-1) := by
  have h₁ := pole_ne_zero hm ht hv
  have h₂ := pole_sq hm ht he
  have h₃ := neg_ne_zero.mpr h₁
  have h₄ : cubic m (poleX m t) = (-poleY m t v)^2 := by rw [neg_sq,h₂]
  constructor
  · have h := simple_at_pole hm ht hv (branch_analytic h₁ h₂ (cubic_analytic ..))
      (by rw [branch_eq h₁ h₂]; exact h₁)
    rwa [branch_eq h₁ h₂,div_self h₁] at h
  have h := simple_at_pole hm ht hv (branch_analytic h₃ h₄ (cubic_analytic ..))
    (by rw [branch_eq h₃ h₄]; exact h₃)
  rwa [branch_eq h₃ h₄,div_neg,div_self h₁] at h

/-- Every affine nonbranch point away from this pole pair is regular
for the three differentials in the ordinary abscissa chart. -/
theorem ordinary (hm : m ≠ 0) (ht : t ≠ 0) (hc : c ≠ poleX m t)
    (hu : u ≠ 0) (he : cubic m c = u^2) (v : ℂ) :
    let w := branch (cubic m) u
    AnalyticAt ℂ (fun z => 1/(2*w z)) c ∧
    AnalyticAt ℂ (fun z => (1-m*z)*(1/(2*w z))) c ∧
    AnalyticAt ℂ (fun z => coeff m t v z (w z)) c := by
  have h := branch_analytic hu he (cubic_analytic ..)
  have hw := branch_eq hu he
  have h₁ : AnalyticAt ℂ (fun z => 1/(2*branch (cubic m) u z)) c :=
    analyticAt_const.div (analyticAt_const.mul h) (by rw [hw]; exact mul_ne_zero two_ne_zero hu)
  refine ⟨h₁,?_,?_⟩
  · exact (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).mul h₁
  exact analyticAt_const.mul (h₁.div (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
    (denom_ne_zero hm ht hc))


end OddZeta.V3.Legendre.Forms.Chart

#lint+ docBlameThm
