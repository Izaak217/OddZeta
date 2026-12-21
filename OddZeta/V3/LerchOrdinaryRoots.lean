module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchOrdinarySelection
public import OddZeta.V3.LerchOrdinaryFourier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Galois action on the full ordinary radical circle · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset ZMod
open scoped Classical


namespace Ordinary

variable {N p e : ℕ} [NeZero N]

/-- A phase with its algebraicity proof retained for the Galois action. -/
def ph (i : ZMod N) : AlgNumbers := ⟨stdAddChar i, phase_mem i⟩

/-- The positive radial root with the same coefficient field. -/
def rad (p N : ℕ) [NeZero N] : AlgNumbers := ⟨radial p N, radial_mem p N⟩

/-- A phase is killed by the circle modulus before scalar extension. -/
theorem ph_pow (i : ZMod N) : ph i ^ N = 1 := Subtype.ext (phase_pow_period i)

/-- Different indices give distinct algebraic phases. -/
theorem ph_injective : Function.Injective (ph (N := N)) :=
  fun _ _ h => injective_stdAddChar (congrArg (fun z : AlgNumbers => (z : ℂ)) h)

/-- Every algebraic root with this exponent occurs in the phase enumeration. -/
theorem ph_exists {u : AlgNumbers} (h : u ^ N = 1) : ∃ i : ZMod N, ph i = u := by
  have he : (u : ℂ) ^ N = 1 := congrArg Subtype.val h
  obtain ⟨i, hi, _⟩ := phase_unique he
  exact ⟨i, Subtype.ext hi⟩

/-- The action on all roots of order dividing N is given by a common exponent. -/
theorem exponent (g : Gamma) (N : ℕ) [NeZero N] :
    ∃ d : ℕ, ∀ j : ZMod N, g (ph j) = ph j ^ d := by
  obtain ⟨i, hi⟩ := ph_exists (N := N) (u := g (ph (1 : ZMod N)))
    (by rw [← map_pow, ph_pow, map_one])
  have he (j : ZMod N) : ph j = ph (1 : ZMod N) ^ j.val := by
    apply Subtype.ext
    change stdAddChar j = stdAddChar (1 : ZMod N) ^ j.val
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_one]
  refine ⟨i.val, fun j => ?_⟩
  rw [he j, map_pow, ← hi, he i, ← pow_mul, ← pow_mul, Nat.mul_comm]

/-- At an even level, the e-th power of the damping root is the inverse of the
fixed positive square root already marked by the prime-log construction. -/
theorem rad_half (q : Nat.Primes) (hN : N = 2 * e) :
    rad q.val N ^ e = (PrimeLogs.root q ^ 2)⁻¹ := by
  have hr : radial q.val N ^ e = radial q.val 2 := by
    have he : (radial q.val N ^ e) ^ 2 = radial q.val 2 ^ 2 := by
      rw [← pow_mul, Nat.mul_comm e 2, ← hN, radial_pow, radial_pow]
    unfold radial at he ⊢
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow] at he
    rw [← Complex.ofReal_pow]
    exact congrArg Complex.ofReal ((pow_left_inj₀ (by positivity) (by positivity)
      (by decide : 2 ≠ 0)).mp (Complex.ofReal_injective he))
  apply Subtype.ext
  change radial q.val N ^ e = (((Real.sqrt (Real.sqrt q.val) : ℂ) ^ 2)⁻¹)
  rw [hr, radial_two, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]

/-- There is an automorphism changing the sign of the chosen square root. No
restriction on the cyclotomic exponent of this automorphism is imposed. -/
theorem flip (q : Nat.Primes) (hN : N = 2 * e) :
    ∃ g : Gamma, g (rad q.val N ^ e) = -(rad q.val N ^ e) := by
  obtain ⟨g, hg⟩ := PrimeLogs.some_odd (p := fun _ : Unit => q)
    (fun _ _ _ => Subsingleton.elim _ _) univ univ_nonempty
  have hu : PrimeLogs.bit g q ≠ 0 := by simpa only [Fintype.sum_unique] using hg
  exact ⟨g, by rw [rad_half q hN, map_inv₀, PrimeLogs.act, PrimeLogs.sign,
    ite_eq_right hu, neg_one_mul, inv_neg]⟩

/-- Galois conjugation permutes the ordinary circle and changes the inverse
Fourier coordinate by a common root-of-unity multiplier. The conjugate chosen
above gives opposite multipliers at the two frequencies separated by e. -/
theorem shifted_circle (q : Nat.Primes) (hN : N = 2 * e) :
    ∃ (g : Gamma) (u : ZMod N ≃ ZMod N) (d : ℕ) (δ : AlgNumbers),
      δ ^ e = -1 ∧
      (∀ j, g (rad q.val N * ph j) = rad q.val N * ph (u j)) ∧
      (∀ j, ph (u j) ^ d = δ * ph j) := by
  obtain ⟨g, hg⟩ := flip q hN
  let t := rad q.val N
  have ht : t ≠ 0 := fun h => radial_ne_zero q.property.one_lt N (congrArg Subtype.val h)
  let z := g t / t
  have hz : z ^ e = -1 := by
    unfold z t
    rw [div_pow, ← map_pow, hg, neg_div, div_self (pow_ne_zero _ ht)]
  have hzN : z ^ N = 1 := by rw [hN, Nat.mul_comm 2 e, pow_mul, hz]; norm_num
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, zero_pow (NeZero.ne N)] at hzN
    exact zero_ne_one hzN
  have hf (j : ZMod N) : (z * g (ph j)) ^ N = 1 := by
    rw [mul_pow, hzN, one_mul, ← map_pow, ph_pow, map_one]
  choose f hu using fun j => ph_exists (hf j)
  have hi : Function.Injective f := by
    intro j k he
    apply ph_injective
    apply g.injective
    apply mul_left_cancel₀ hz0
    rw [← hu, ← hu, he]
  let u := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi, rfl⟩)
  obtain ⟨d, hd⟩ := exponent g.symm N
  refine ⟨g, u, d, g.symm z, ?_, ?_, ?_⟩
  · rw [← map_pow, hz, map_neg, map_one]
  · intro j
    change g (t * ph j) = t * ph (f j)
    rw [map_mul, hu, ← mul_assoc, show t * z = g t by
      unfold z; rw [mul_div_cancel₀ _ ht]]
  · intro j
    change ph (f j) ^ d = _
    rw [← hd, hu, map_mul, AlgEquiv.symm_apply_apply]

end Ordinary

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
