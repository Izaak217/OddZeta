module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterLogEuler
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.NormNum

/-! # A vanishing common-level logarithmic coefficient · v3.0.0

The quadratic character of conductor 17 loses its weight-one Fourier
coefficient upon inflation to 68, although its primitive L-value is
nonzero. The corresponding coefficient at order three is nonzero.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Distribution

open Finset DirichletCharacter

/-- At weight one, one new prime with character value one is enough to
kill the whole common-level coefficient. -/
theorem cancel_at_prime {N p : ℕ} [NeZero N] (i : Index) (hi : i.j = 1)
    (h : i.f ∣ N) (hp : p.Prime) (hN : p ∣ N) (hf : ¬p ∣ i.f)
    (he : i.χ (p : ZMod i.f) = 1) :
    response (changeLevel h i.χ) 1 = 0 := by
  have hm : p ∈ N.primeFactors \ i.f.primeFactors :=
    mem_sdiff.mpr ⟨hp.mem_primeFactors' hN, fun h' => hf (Nat.dvd_of_mem_primeFactors h')⟩
  have hz : factor i.χ⁻¹ 1 p = 0 := by
    rw [factor, MulChar.inv_apply_eq_inv', he, inv_one, Nat.sub_self, pow_zero, one_mul, sub_self]
  rw [logarithmic_euler i hi h, multiplier, prod_eq_zero hm hz, mul_zero, zero_mul]

/-- The field of 17 elements for the explicit test. -/
local instance primeSeventeen : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The quadratic character of conductor 17 with complex values. -/
def quadratic17 : DirichletCharacter ℂ 17 :=
  (quadraticChar (ZMod 17)).ringHomComp (Int.castRingHom ℂ)

/-- Nontriviality descends from the integral quadratic character. -/
theorem quadratic17_ne : quadratic17 ≠ 1 := by
  have hi : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  apply (MulChar.ringHomComp_ne_one_iff hi).mpr
  apply quadraticChar_ne_one
  rw [ZMod.ringChar_zmod_n]
  decide

/-- At this prime modulus the nonprincipal character is primitive. -/
theorem quadratic17_primitive : quadratic17.IsPrimitive := by
  have h := (Nat.dvd_prime (show Nat.Prime 17 by decide)).mp quadratic17.conductor_dvd_level
  exact h.resolve_left (mt quadratic17.eq_one_iff_conductor_eq_one.mpr quadratic17_ne)

/-- The character takes the value one on nonzero squares. -/
theorem quadratic17_square {x : ZMod 17} (hx : x ≠ 0) : quadratic17 (x ^ 2) = 1 := by
  rw [quadratic17, MulChar.ringHomComp_apply, quadraticChar_sq_one' hx, map_one]

/-- The sign is even since 4 squared is minus one. -/
theorem quadratic17_even : quadratic17 (-1) = 1 := by
  rw [show (-1 : ZMod 17) = 4^2 by decide]
  exact quadratic17_square (by decide)

/-- The new prime splits since 6 squared is two. -/
theorem quadratic17_two : quadratic17 (2 : ZMod 17) = 1 := by
  rw [show (2 : ZMod 17) = 6^2 by decide]
  exact quadratic17_square (by decide)

/-- The primitive first-weight index for the order-17 character. -/
def first17 : Index where
  j := 1
  f := 17
  χ := quadratic17
  hj := by decide
  hf := by decide
  prim := quadratic17_primitive
  parity := by simpa using quadratic17_even
  regular := Or.inl quadratic17_ne

/-- The example at level 68, with the original order-one value and
the order-three coefficient recorded on either side of the cancellation. -/
theorem cancellation68 :
    quadratic17.LFunction 1 ≠ 0 ∧
    response (changeLevel (by decide : 17 ∣ 68) quadratic17) 1 = 0 ∧
    response (changeLevel (by decide : 17 ∣ 68) quadratic17) 3 ≠ 0 := by
  refine ⟨?_, ?_, euler_ne _ (by decide)⟩
  · simpa only [first17, Index.value, Nat.cast_one] using first17.value_ne
  · apply cancel_at_prime first17 rfl (by decide : 17 ∣ 68) Nat.prime_two (by decide) (by decide)
    change quadratic17 ((2 : ℕ) : ZMod 17) = 1
    rw [show ((2 : ℕ) : ZMod 17) = 2 by decide]
    exact quadratic17_two

end OddZeta.V3.Character.Distribution

#lint+ docBlameThm

