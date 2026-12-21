module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveTensor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The marked additive lift of the complex logarithm · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Abelian

open Finset
open scoped Classical

open Primitive


/-- Choose a rational-linear retraction of the embedding of ℚ in ℝ. -/
theorem rational_projection : ∃ f : ℝ →ₗ[ℚ] ℚ, ∀ q : ℚ, f q = q := by
  let i := Algebra.linearMap ℚ ℝ
  have hi : Function.Injective i := Rat.cast_injective
  obtain ⟨f,hf⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨f,fun q ↦ DFunLike.congr_fun hf q⟩

/-- A rational linear functional fixing rational turns. -/
def project : ℝ →ₗ[ℚ] ℚ := rational_projection.choose

/-- The correction takes values in the rational Tate line. -/
def turns (z : ℂ) : ℚ := project ((Complex.log z).im / (2 * Real.pi))

/-- Removing the rational part of the argument fixes the choice of logarithm. -/
def adjusted (z : ℂ) : ℂ := Complex.log z - turns z * tau

/-- The ambiguity in the principal logarithm cancels in the adjusted lift. -/
theorem adjusted_mul {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    adjusted (x*y) = adjusted x + adjusted y := by
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp
    (show Complex.exp (Complex.log (x*y)) = Complex.exp (Complex.log x + Complex.log y) by
      rw [Complex.exp_log (mul_ne_zero hx hy),Complex.exp_add,
        Complex.exp_log hx,Complex.exp_log hy])
  have he : (Complex.log (x*y)).im / (2 * Real.pi) =
      (Complex.log x).im / (2 * Real.pi) + (Complex.log y).im / (2 * Real.pi) +
        ((n : ℚ) : ℝ) := by
    rw [hn]
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat,
      Complex.im_ofNat, Complex.I_im, Complex.I_re,Rat.cast_intCast]
    field_simp [Real.pi_ne_zero]
    ring
  have hp : turns (x*y) = turns x + turns y + n := by
    unfold turns
    rw [he,map_add,map_add]
    exact congrArg (turns x + turns y + ·) (rational_projection.choose_spec n)
  rw [adjusted,adjusted,adjusted,hp,Rat.cast_add,Rat.cast_add,Rat.cast_intCast,hn,tau]
  ring

/-- Positive reals retain their ordinary real logarithms. -/
theorem adjusted_real {x : ℝ} (hx : 0 ≤ x) : adjusted x = (Real.log x : ℂ) := by
  simp [adjusted,turns,← Complex.ofReal_log hx]

variable {V : Type} [AddCommGroup V] [Module ℂ V] {v : ℂ → V}

/-- The marked lift is linear on the universal bracket space. -/
theorem logarithm_exists (U : Universal v) :
    ∃ L : V →ₗ[ℂ] ℂ, ∀ x : AlgNumbers, x ≠ 0 → L (v x) = adjusted x :=
  U (fun x ↦ adjusted x) (fun x y hx hy ↦ adjusted_mul
    (x := (x : ℂ)) (y := (y : ℂ)) (fun he ↦ hx (Subtype.ext he))
    (fun he ↦ hy (Subtype.ext he)))

/-- The logarithm over the coefficient field. -/
def logarithm (U : Universal v) : V →ₗ[AlgNumbers] ℂ :=
  (logarithm_exists U).choose.restrictScalars AlgNumbers

/-- Evaluation on any nonzero algebraic argument. -/
theorem logarithm_apply (U : Universal v) {x : ℂ} (hx : x ∈ AlgNumbers) (hn : x ≠ 0) :
    logarithm U (v x) = adjusted x :=
  (logarithm_exists U).choose_spec ⟨x,hx⟩ (fun he ↦ hn (congrArg Subtype.val he))

/-- The marked logarithm at all rational primes. -/
theorem logarithm_prime (U : Universal v) (q : Nat.Primes) :
    logarithm U (v (q.val : ℂ)) = (Real.log q.val : ℂ) := by
  rw [logarithm_apply U (by simp) (Nat.cast_ne_zero.mpr q.property.ne_zero),
    ← Complex.ofReal_natCast, adjusted_real (Nat.cast_nonneg _)]

end OddZeta.V3.Lerch.Abelian
end

#lint+ docBlameThm
