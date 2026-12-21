module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreOval
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreFlow · v3.0.0

Global uniqueness for the regular real elliptic flow by local
ODE uniqueness and connectedness.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms.Abel

open Real Set MeasureTheory Filter Topology

variable {m s t a b x y u v : ℝ}


/-- Two global solutions of an autonomous continuously differentiable
system which coincide once coincide everywhere. -/
theorem autonomous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} (hv : ContDiff ℝ 1 V) {f g : ℝ → E}
    (hf : ∀ x, HasDerivAt f (V (f x)) x) (hg : ∀ x, HasDerivAt g (V (g x)) x)
    (h : f 0 = g 0) : f = g := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  have hgc : Continuous g := continuous_iff_continuousAt.mpr (fun x => (hg x).continuousAt)
  have hc : IsClopen {x | f x = g x} := by
    refine ⟨isClosed_eq hfc hgc,isOpen_iff_mem_nhds.mpr ?_⟩
    intro a ha
    change f a = g a at ha
    obtain ⟨K,T,hT,hl⟩ := (hv.contDiffAt (x := f a)).exists_lipschitzOnWith
    have hT' : T ∈ 𝓝 (g a) := ha ▸ hT
    exact ODE_solution_unique_of_eventually (v := fun _ => V) (s := fun _ => T)
      (Eventually.of_forall fun _ => hl)
      ((hfc.continuousAt.eventually hT).mono (fun x hx => ⟨hf x,hx⟩))
      ((hgc.continuousAt.eventually hT').mono (fun x hx => ⟨hg x,hx⟩)) ha
  funext x
  exact show x ∈ {x | f x = g x} by rw [hc.eq_univ ⟨0,h⟩]; trivial

/-- The two polynomial equations uniquely identify each translate of
the actual real coordinates. -/
theorem translate (hm : m ∈ Ioo (0:ℝ) 1) {f g : ℝ → ℝ} (v : ℝ)
    (hf : ∀ x, HasDerivAt f (2*g x) x) (hg : ∀ x, HasDerivAt g (poly' m (f x)) x)
    (h₁ : f 0 = absc hm v) (h₂ : g 0 = ord hm v) (u : ℝ) :
    absc hm (u+v) = f u ∧ ord hm (u+v) = g u := by
  let V : ℝ × ℝ → ℝ × ℝ := fun p => (2*p.2,poly' m p.1)
  have hv : ContDiff ℝ 1 V := by unfold V poly'; fun_prop
  have hf' (x : ℝ) : HasDerivAt (fun r => absc hm (r+v)) (2*ord hm (x+v)) x := by
    simpa using! (absc_deriv hm (x+v)).comp x ((hasDerivAt_id' x).add_const v)
  have hg' (x : ℝ) : HasDerivAt (fun r => ord hm (r+v)) (poly' m (absc hm (x+v))) x := by
    simpa using! (ord_deriv hm (x+v)).comp x ((hasDerivAt_id' x).add_const v)
  have he := autonomous (f := fun r => (absc hm (r+v),ord hm (r+v))) (g := fun r => (f r,g r))
    hv (fun x => (hf' x).prodMk (hg' x)) (fun x => (hf x).prodMk (hg x)) (by simp [h₁,h₂])
  exact Prod.mk.inj (congrFun he u)


end OddZeta.V3.Legendre.Forms.Abel

#lint+ docBlameThm
