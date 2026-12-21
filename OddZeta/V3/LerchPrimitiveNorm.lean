module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveDescent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The complementary orbit bound from the actual complex conjugates · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


namespace SignOrbit

variable {m : ℕ} [NeZero m] {y R z : AlgNumbers} {q : Nat.Primes} {f : AlgNumbers → AlgNumbers}
    (H : SignOrbit q m R y f)

include H

omit [NeZero m] in
/-- The radical has norm equal to the positive square root of the prime. -/
theorem norm_radical : ‖(R : ℂ)‖ = Real.sqrt q.val := by
  have he : (R : ℂ) ^ 2 = q.val := by exact_mod_cast H.square
  rw [← Real.sqrt_sq (norm_nonneg (R : ℂ)), ← norm_pow, he, Complex.norm_natCast]

/-- Each rescaled signed value has norm one. -/
theorem norm_phase (hz : z ∈ primitiveRoots m AlgNumbers) :
    ‖((R * f z : AlgNumbers) : ℂ)‖ = 1 := by
  have hr : ((R * f z) ^ 2) ^ m = 1 :=
    by rw [H.root hz,((mem_primitiveRoots (NeZero.pos m)).mp hz).pow_eq_one]
  have ht : ((R * f z : AlgNumbers) : ℂ) ^ (2*m) = 1 := by
    rw [pow_mul]
    exact congrArg Subtype.val hr
  exact Complex.norm_eq_one_of_pow_eq_one ht (NeZero.ne (2*m))

/-- A uniform upper bound on the complementary factor, proved for
each choice of sign. -/
theorem norm_integer {a : ℤ} (ha : signedProduct m R f = a) :
    (a.natAbs : ℝ) ≤ (Real.sqrt q.val + 1) ^ m.totient := by
  have he : ‖((signedProduct m R f : AlgNumbers) : ℂ)‖ = a.natAbs := by
    rw [ha]
    simp
  rw [← he]
  let ι := algebraMap AlgNumbers ℂ
  change ‖ι (signedProduct m R f)‖ ≤ _
  rw [signedProduct,map_prod,norm_prod]
  calc
    _ ≤ ∏ _z ∈ primitiveRoots m AlgNumbers, (Real.sqrt q.val + 1) := by
      refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) ?_
      intro z hz
      rw [map_sub]
      exact (norm_sub_le _ _).trans_eq (congrArg₂ (· + ·) H.norm_radical (H.norm_phase hz))
    _ = _ := by rw [prod_const,H.primitive.card_primitiveRoots]

end SignOrbit

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
