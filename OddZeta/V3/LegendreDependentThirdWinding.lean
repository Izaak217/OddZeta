module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdPrincipal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Dependent third-kind values · v3.0.2

The same integer that clears the divisor measures the rational
half-period defect of the first-kind row. This uses the actual group
homomorphism and its real kernel.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Forms Forms.Abel Beta
open scoped Classical

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)] {s : D.Selection}
variable {i : I} {k : J i}

/-- The defect of the first-kind values is an exact rational multiple
of the real half-period, with denominator dividing the divisor clearing. -/
theorem Clearing.winding (C : Clearing s i k) :
    ∃ n : ℤ, first D i k - (∑ b : Fiber s i, (coord s i k b:ℂ) * first D i b) =
      ((n:ℂ) / C.N) * (K (D.m i):ℂ) := by
  let m := D.m i
  let z (j : J i) := F m (D.t i j)
  let u := C.N • z k - ∑ b : Fiber s i, C.coeff b • z b
  have he : parameterHom (D.hm i) ((2:ℕ) • u) = 0 := by
    unfold u
    rw [map_nsmul,map_sub,map_nsmul,map_sum]
    simp only [map_zsmul]
    exact C.relation
  obtain ⟨n,hn,_⟩ := disp_period (D.hm i) (u := (2:ℕ) • u) he
  have hi (b : Fiber s i) : (C.coeff b:ℝ) = (C.N:ℝ) * (coord s i k b:ℝ) := by
    exact_mod_cast C.integral b
  have hw : (C.N:ℝ) * (z k - ∑ b : Fiber s i, (coord s i k b:ℝ) * z b) =
      n * K m := by
    simp only [u,nsmul_eq_mul,zsmul_eq_mul,hi,mul_assoc,← Finset.mul_sum,Nat.cast_ofNat] at hn
    change (2:ℝ) * _ = _ at hn
    rw [mul_sub]
    linear_combination hn / 2
  have hc : (C.N:ℂ) * (first D i k - ∑ b : Fiber s i, (coord s i k b:ℂ) * first D i b) =
      (n:ℂ) * (K (D.m i):ℂ) := by
    unfold first
    exact_mod_cast hw
  refine ⟨n,?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff (Nat.cast_ne_zero.mpr C.positive.ne'),mul_comm]
  exact hc

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
