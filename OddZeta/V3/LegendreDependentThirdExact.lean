module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdCorrection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Dependent third-kind values · v3.0.2

An exact constant formula for functions normalized at both real
branch points. The rational half-period defect is obtained from the
group relation for the very same clearing.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Forms Forms.Abel Beta
open scoped Classical

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)] {s : D.Selection}
variable {C : ∀ i k, Clearing s i k} {f : Principal C}

/-- The unique correction is −q E, simultaneously for every upper
integration endpoint. The integer n may depend on the pole and q=n/N. -/
theorem Principal.Closed.exact_reduction (hf : f.Closed) (i : I) (k : J i) :
    ∃ q : ℚ,
      (∃ n : ℤ, q = n / ((C i k).N:ℚ)) ∧
      first D i k - (∑ b : Fiber s i, (coord s i k b:ℂ) * first D i b) =
        (q:ℂ) * (K (D.m i):ℂ) ∧
      ∀ j : J i, T D ⟨i,j,k⟩ =
        (∑ b : Fiber s i, (coord s i k b:ℂ) * T D ⟨i,j,b⟩) +
        f.differential.L ⟨i,j,k⟩ - (q:ℂ) * (E (D.m i):ℂ) * first D i j := by
  obtain ⟨n,hn⟩ := (C i k).winding
  let q := (n:ℚ) / (C i k).N
  have hq : first D i k - (∑ b : Fiber s i, (coord s i k b:ℂ) * first D i b) =
      (q:ℂ) * (K (D.m i):ℂ) := by
    simpa only [q,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast] using hn
  have he : f.differential.coefficient i k = -(q:ℂ) * (E (D.m i):ℂ) := by
    apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (K_pos (D.hm i)).ne')
    rw [hf.correction,hq]
    ring
  refine ⟨q,⟨n,rfl⟩,hq,fun j => ?_⟩
  have hu := f.interior i j k
  rw [he] at hu
  linear_combination hu

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
