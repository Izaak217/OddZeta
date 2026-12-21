module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaWeightTransfer
public import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The additive Fourier transform satisfies an exact fiber mean value law · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.GammaWeight

open Finset
open scoped Classical


namespace Dist

open Character.Distribution

open ZMod (stdAddChar dft dft_apply)

variable {N m k : ℕ} [NeZero N] [NeZero m] [NeZero k]

/-- The positive-sign transform, convenient for the existing root filter. -/
def fourier (f : ZMod N → ℂ) (a : ZMod N) : ℂ := dft f (-a)

/-- A direct sum with no normalization in the forward transform. -/
theorem fourier_eq (f : ZMod N → ℂ) (a : ZMod N) :
    fourier f a = ∑ x, stdAddChar (x*a) * f x := by
  simp only [fourier,dft_apply,mul_neg,neg_neg,smul_eq_mul]

/-- Pushing forward a function under multiplication pulls back the frequency. -/
theorem fourier_transfer (r : ℕ) (f : ZMod N → ℂ) (a : ZMod N) :
    fourier (transfer r f) a = fourier f (r*a) := by
  rw [fourier_eq,fourier_eq]
  simp only [transfer,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_ite_eq,ite_eq_left (mem_univ _),mul_assoc,mul_left_comm (r : ZMod N)]

/-- The additive character factors into the base phase and a root of
unity raised to the canonical nonnegative frequency. -/
theorem lift_phase (x : ZMod (m*k)) (a : ZMod m) (j : ZMod k) :
    stdAddChar (x * lift (a,j)) =
      stdAddChar (x * (a.val : ZMod (m*k))) * (stdAddChar j)^x.val := by
  have he := phase_mul m k j.val
  rw [ZMod.natCast_zmod_val] at he
  rw [lift,mul_add,AddChar.map_add_eq_mul,← he,← AddChar.map_nsmul_eq_pow,
    nsmul_eq_mul,ZMod.natCast_zmod_val]

/-- All divisors work, including overlapping factors m and k. -/
theorem mean {f : ZMod (m*k) → ℂ} (hf : f ∈ space (m*k)) (a : ZMod m) :
    (∑ j : ZMod k, fourier f (lift (a,j))) = k * fourier f (multiple k a) := by
  rw [multiple,← fourier_transfer,fourier_eq,mul_sum]
  simp_rw [fourier_eq]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [lift_phase,← sum_mul,← mul_sum,root_sum,transfer_ite hf]
  split_ifs <;> ring

end Dist


end OddZeta.V3.GammaWeight
end

#lint+ docBlameThm
