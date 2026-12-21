module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Dependent third-kind values · v3.0.2

The coefficient discarded over the ordinary base can be evaluated
exactly when both branch points have normalized value one.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Forms Forms.Abel Beta
open scoped Classical

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)] {s : D.Selection}
variable {C : ∀ i k, Clearing s i k} {f : Principal C}

/-- The coefficient of the first-kind reading in a single reduction. -/
def Differential.coefficient (g : Differential s) (i : I) (k : J i) : ℂ :=
  (g.corr i k:ℂ) / (2 * g.N i k) +
    (∑ b : Fiber s i, (coord s i k b:ℂ) * offset D i b) - offset D i k

/-- Normalize the integrated pole identity, either at a marked point
or at the final branch point. -/
theorem Differential.normalize (g : Differential s) (i : I) (k : J i)
    (U : J i → ℂ) (z W : ℂ)
    (he : W = (g.N i k:ℂ) * (2 * U k -
      ∑ b : Fiber s i, (coord s i k b:ℂ) * (2 * U b)) - (g.corr i k:ℂ) * z) :
    U k - offset D i k * z -
      (∑ b : Fiber s i, (coord s i k b:ℂ) * (U b - offset D i b * z)) =
      W / (2 * g.N i k) + g.coefficient i k * z := by
  have hn : (g.N i k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (g.positive i k).ne'
  have hs : (∑ b : Fiber s i, (coord s i k b:ℂ) * (2 * U b)) =
      2 * ∑ b : Fiber s i, (coord s i k b:ℂ) * U b := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hc : (∑ b : Fiber s i, (coord s i k b:ℂ) * (U b - offset D i b * z)) =
      (∑ b : Fiber s i, (coord s i k b:ℂ) * U b) -
      (∑ b : Fiber s i, (coord s i k b:ℂ) * offset D i b) * z := by
    simp only [mul_sub,Finset.sum_sub_distrib,Finset.sum_mul,mul_assoc]
  rw [hc,he,hs,coefficient]
  field_simp
  ring

/-- The principal logarithm has no winding term on the positive oval. -/
theorem Principal.interior (f : Principal C) (i : I) (j k : J i) :
    T D ⟨i,j,k⟩ - (∑ b : Fiber s i, (coord s i k b:ℂ) * T D ⟨i,j,b⟩) =
      f.differential.L ⟨i,j,k⟩ + f.differential.coefficient i k * first D i j := by
  have he := f.differential.normalize i k
    (fun a => scale D i a * value D ⟨i,j,a⟩) (first D i j)
    (f.differential.branch i k (D.t i j) - f.differential.branch i k 0)
    (by simpa only [mul_assoc] using f.differential.integrate i j k)
  rw [f.logarithm]
  have hz : f.differential.branch i k 0 = 0 := by
    change Complex.log (f.f i k 0) = 0
    rw [f.initial,Complex.ofReal_one,Complex.log_one]
  rw [hz,sub_zero] at he
  exact he

/-- The complete arc identifies the coefficient times K without division. -/
theorem Principal.Closed.correction (hf : f.Closed) (i : I) (k : J i) :
    f.differential.coefficient i k * (K (D.m i):ℂ) =
      -(E (D.m i):ℂ) * (first D i k -
        ∑ b : Fiber s i, (coord s i k b:ℂ) * first D i b) := by
  have he := f.differential.normalize i k (topPole D i) (K (D.m i)) 0 (hf.integrate i k)
  rw [zero_div,zero_add] at he
  rw [← he]
  have hx (a : J i) : topPole D i a - offset D i a * (K (D.m i):ℂ) =
      -(E (D.m i):ℂ) * first D i a := by unfold topPole; ring
  simp only [hx,mul_sub,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
