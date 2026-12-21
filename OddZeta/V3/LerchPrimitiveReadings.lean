module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveMeets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The specified signed phase and all its actual valuation readings · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


open Ordinary
variable {V : Type} [AddCommGroup V] [Module ℂ V] {v : ℂ → V}
    {q : Nat.Primes} {ℓ m e Q : ℕ} [NeZero e] [NeZero Q] {b : ZMod Q}

/-- The additive readings supplied by a logarithmic bracket space on nonzero algebraic
arguments. No local primitivity, orbit or conductor hypotheses enter this property. -/
def FiniteReadings (v : ℂ → V) : Prop :=
  ∀ {ℓ : ℕ} (A : Adic ℓ), ∃ L : Module.Dual ℂ V,
    ∀ x : AlgNumbers, x ≠ 0 → L (v (x : ℂ)) = A.v x

/-- The positive reciprocal square root on the chosen radical circle. -/
def squareBase (q : Nat.Primes) (e : ℕ) [NeZero e] : AlgNumbers :=
  (rad q.val (2*e) ^ e)⁻¹

/-- Its square recovers the ordinary prime. -/
theorem squareBase_sq (q : Nat.Primes) (e : ℕ) [NeZero e] : squareBase q e ^ 2 = q.val := by
  have ha : rad q.val (2*e) ^ (2*e) = (q.val : AlgNumbers)⁻¹ := Subtype.ext (radial_pow _ _)
  rw [squareBase,inv_pow,← pow_mul,Nat.mul_comm e 2,ha,inv_inv]

omit [NeZero e] in
/-- The square of the phase has the specified primitive order, over the
algebraic numbers as well as over the complex numbers. -/
theorem primitive_lift (ho : labelOrder (2 * e) b = m) :
    IsPrimitiveRoot ((ph b ^ e) ^ 2) m := by
  have hp : IsPrimitiveRoot (algebraMap AlgNumbers ℂ ((ph b ^ e) ^ 2)) m := by
    change IsPrimitiveRoot (label e b ^ 2) m
    rw [square]
    exact IsPrimitiveRoot.iff_orderOf.mpr ho
  exact hp.of_map_of_injective (algebraMap AlgNumbers ℂ).injective

/-- Evaluating the lifted argument in the actual complex embedding. -/
theorem lift_value (q : Nat.Primes) (e : ℕ) [NeZero e] (b : ZMod Q) :
    ((ph b ^ e / squareBase q e : AlgNumbers) : ℂ) =
      radial q.val (2*e) ^ e * label e b := by
  rw [squareBase,div_inv_eq_mul,mul_comm]
  rfl

/-- Any meeting place yields the precise functional used by the local sign test. -/
theorem at_sign (F : FiniteReadings v) (hq : ¬ℓ ∣ q.val) (hℓ : ¬ℓ ∣ 2 * m)
    (h : Meets ℓ (ph b ^ e / squareBase q e)) : AtSign v q e m ℓ b := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨L,hL⟩ := F A
  refine ⟨A,L,hq,hℓ,Or.inr ?_,fun i ↦ ?_⟩
  · rw [← lift_value]
    exact hA
  · apply hL (1 - rad q.val (2 * e) * ph i)
    intro he
    have hv : (1 : ℂ) - radial q.val (2*e) * stdAddChar i = 0 := congrArg Subtype.val he
    exact (radial_radical q (2*e)).mul_ne (NeZero.pos Q) (phase_pow_period i)
      (sub_eq_zero.mp hv).symm

/-- Every primitive input conductor is odd or a multiple of four. This follows
from the nonzero Fourier transform and the wrong-order opposite phase. -/
theorem index_allowed (i : Index) : Odd i.f ∨ 4 ∣ i.f := by
  have h := Boundary.fourier_independent (fun _ : Unit ↦ i.χ)
    (fun _ _ _ ↦ Subsingleton.elim _ _)
  by_contra hn
  apply h.ne_zero ()
  funext b
  have ht : packet i (stdAddChar b) = 0 :=
    by_contra fun he ↦ hn (packet_admissible _ _ he)
  rw [packet_phase i rfl] at ht
  exact ht

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
