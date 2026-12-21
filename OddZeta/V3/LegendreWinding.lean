module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreAmplitude
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreWinding · v3.0.0

Exact real periods of both primitives, with their joint winding
multiplicity in the chosen orientation.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms.Abel

open Real Set MeasureTheory Filter Topology

variable {m s t a b x y u v : ℝ}


/-- A differentiable function with zero derivative is constant. -/
theorem constant {f : ℝ → ℝ} (hf : ∀ a, HasDerivAt f 0 a) (a b : ℝ) :
    f a = f b := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := b) (b := a)
    (f := f) (f' := fun _ => 0) (fun x _ => hf x) intervalIntegrable_const
  apply sub_eq_zero.mp
  simpa using h.symm

/-- A primitive vanishing at zero of an even, π-periodic integrand
takes the value 2n times its quarter-period at nπ. -/
theorem primitive_period {f g : ℝ → ℝ} (hg : ∀ a, HasDerivAt f (g a) a)
    (hf : f 0 = 0) (he : ∀ a, g (-a) = g a) (hp : Function.Periodic g π)
    (n : ℤ) : f (n*π) = n*(2*f (π/2)) := by
  have hneg (x : ℝ) : HasDerivAt (fun a => f (-a) + f a) 0 x := by
    have h := ((hg (-x)).comp x (hasDerivAt_id' x).neg).add (hg x)
    simpa only [he,mul_neg,mul_one,neg_add_cancel] using! h
  have hn := constant hneg (π/2) 0
  simp only [neg_zero,hf,add_zero] at hn
  have hdiff (x : ℝ) : HasDerivAt (fun a => f (a+π) - f a) 0 x := by
    have h := ((hg (x+π)).comp x ((hasDerivAt_id' x).add_const π)).sub (hg x)
    simpa only [hp x,mul_one,sub_self] using! h
  have hlin : Function.Periodic (fun x => f x - (x/π)*(2*f (π/2))) π := by
    intro x
    have h := constant hdiff x (-(π/2))
    rw [show -(π/2)+π = π/2 by ring] at h
    dsimp only
    rw [add_div,div_self pi_ne_zero]
    linarith
  have h := hlin.zsmul_eq n
  simpa [zsmul_eq_mul,pi_ne_zero,hf,sub_eq_zero] using h

/-- Complete winding of the real oval under the first integral. -/
theorem U_period (hm : m ∈ Ioo (0:ℝ) 1) (n : ℤ) : U m (n*π) = n*(2*K m) := by
  rw [K_eq hm]
  exact primitive_period (U_deriv hm) (by simp [U]) (by simp [D,X]) (by
    intro a
    simp [D,X]) n

/-- The second-kind winding has the same integer multiplicity. -/
theorem W_period (hm : m ∈ Ioo (0:ℝ) 1) (n : ℤ) : W m (n*π) = n*(2*E m) := by
  rw [E_eq hm]
  exact primitive_period (W_deriv hm) (by simp [W]) (by simp [D,X]) (by
    intro a
    simp [D,X]) n


end OddZeta.V3.Legendre.Forms.Abel

#lint+ docBlameThm
