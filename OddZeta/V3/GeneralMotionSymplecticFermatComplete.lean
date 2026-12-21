module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticFermatRecovery

/-! # Every complete Fermat beta period over the selected power field · v3.0.0

The sum of the two rational parameters has denominator dividing
the same level. This includes the integral sum and the case of a
sum greater than one.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

namespace Fermat

open Period (OldRow Cyclic Powers moments PairClosed)
open GammaWeight (Num)
open GammaToric (symbol)
open scoped Classical

variable {Γ K I A : Type} [Group Γ] [Field K] {T : RowTheory Γ K}
    {B : IntermediateField ℚ ℂ} {N : ℕ} [NeZero N] [Fintype I]
    {d : I → Num N → ℤ} {M : ℤ} {c : A → B}

open GammaWeight (weight gamma exponent reading reading_exp reading_iff two_pi_mem Nonpole)
open GammaWeight.Dist (relativeLogs transfer_span log_relation logs_le)

namespace Selection

variable (S : Selection N)

/-- Complete Euler beta integral at any two positive rational
arguments with denominators dividing the given level. -/
theorem complete (hp : (Real.pi : ℂ) ∈ B) {x y : ℚ} (hx : 0 < x) (hy : 0 < y)
    (hd : x.den ∣ N) (he : y.den ∣ N) :
    IsAlgebraic (S.base B) (Complex.betaIntegral (x : ℂ) (y : ℂ)) := by
  have hr (a : ℚ) (ha : 0 < a) : 0 < (a : ℂ).re := by
    rw [← Complex.ofReal_ratCast,Complex.ofReal_re]
    exact_mod_cast ha
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (hr _ hx) (hr _ hy),← Rat.cast_add]
  have hxy := (Rat.add_den_dvd_lcm x y).trans (Nat.lcm_dvd hd he)
  have f := S.rational hp (GammaWeight.positive_nonpole hx) hd
  have g := S.rational hp (GammaWeight.positive_nonpole hy) he
  have t := S.rational hp (GammaWeight.positive_nonpole (add_pos hx hy)) hxy
  exact mem_algebraicClosure_iff.mp ((algebraicClosure (S.base B) ℂ).div_mem
    (mem_algebraicClosure_iff.mpr (f.mul g)) (mem_algebraicClosure_iff.mpr t))

end Selection

end Fermat
end OddZeta.V3.Symplectic

#lint+ docBlameThm
