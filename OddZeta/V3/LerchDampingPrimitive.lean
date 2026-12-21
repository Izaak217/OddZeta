module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingOrbitPlace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The primitive place test on the actual nonzero support · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open ZMod

variable {e M Q m p c d : ℕ} [NeZero e] [NeZero Q] {t : ℂ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- One extension of a primitive place at an orbit whose chosen label has a
nonzero coefficient. All arithmetic inputs are stated before summing against
the coefficient array. -/
def PlaceAt (e m p c : ℕ) (t : ℂ) (w : ZMod Q → ℂ) (x : ZMod Q → V)
    (U : Submodule ℂ V) : Prop :=
  ∃ (b : ZMod Q) (O : Finset ℂ) (D : Adic p) (L : V →ₗ[ℂ] ℂ),
    w b ≠ 0 ∧ labelOrder e b = m ∧ ¬p ∣ m ∧ label e b ∈ O ∧
    (∀ z ∈ O, z ^ m = 1) ∧ D.v t = 0 ∧ D.Close (t ^ e * label e b) ∧
    D.v (∏ z ∈ O, ((t ^ e)⁻¹ - z)) = c ∧ (∀ y ∈ U, L y = 0) ∧
    ∀ i, L (x i) = (D.v (1 - t * stdAddChar i) : ℂ)

/-- The valuation of a twist of a local unit is still zero. -/
theorem Adic.phase_unit (D : Adic p) (ht : t ≠ 0) (hu : D.v t = 0) (b : ZMod Q) :
    D.v (t * stdAddChar b) = 0 := by
  rw [D.mul ht (phase_nonzero b), hu, D.root (NeZero.pos _) (phase_pow_period b), add_zero]

/-- The primitive place, the derivative product and the odd unramified
normalization give all hypotheses of the faithful local Fourier test. -/
theorem primitive_test (hQ : Q = e * M) (ht : Radical t)
    (w : ZMod Q → ℂ) (x : ZMod Q → V) (U : Submodule ℂ V)
    (hmax : m ∈ maxOrders e w) (hplace : PlaceAt e m p c t w x U) :
    PrimitiveTest e M c (e.factorization p) w x U := by
  obtain ⟨b, O, D, L, hb, ho, hp, hO, hroot, hu, hred, hval, hU, hL⟩ := hplace
  have hm := order_pos (mem_filter.mp hmax).1
  have h₁ := ht.pow (NeZero.pos e)
  have h₂ : D.v (t ^ e) = 0 := by rw [D.pow ht.1, hu, mul_zero]
  have hn : (t * stdAddChar b) ^ e ≠ 1 := by
    rw [mul_pow]
    exact h₁.mul_ne hm (hroot _ hO)
  have hc : D.v (1 - (t * stdAddChar b) ^ e) = c := by
    rw [mul_pow, ← label, ← D.orbit_exponent h₁ h₂ hm hp O hroot hO hred, hval]
  refine ⟨b, L, D.values (mul_ne_zero ht.1 (phase_nonzero b)) (D.phase_unit ht.1 hu b)
    hn hc, hb, hU, ?_, ?_⟩
  · intro j
    rw [hL, orbit_phase hQ, ← mul_assoc]
    rfl
  · intro i hi hne
    rw [hL, Complex.ofReal_eq_zero]
    by_contra hv
    have hi0 := mul_ne_zero ht.1 (phase_nonzero i)
    have hiu := D.phase_unit ht.1 hu i
    have hclose := D.close_pow hi0 hiu (D.close_of_nonzero hi0 hiu hv) e
    rw [mul_pow, ← label] at hclose
    exact hne ((same_label hQ b i).mp
      (D.isolate_label h₁.1 h₂ hm hp w b ho hred (maximal_label hmax).2 hi hclose))

/-- Primitive norm divisibility with ordinary normalized valuation inputs.
This includes the case of order-one rotation and arbitrary archimedean size. -/
theorem primitive_product_dvd (hQ : Q = e * M) (ht : Radical t)
    (χ : AddChar (ZMod e) ℂ) (hi : Function.Injective χ) (w : ZMod Q → ℂ)
    (hc : ∀ b, w (b + (M : ZMod Q)) = (χ 1)⁻¹ * w b)
    (x : ZMod Q → V) (U : Submodule ℂ V) (hU : (∑ b, w b • x b) ∈ U)
    (D : Ideals d) (ord : D.I → ℕ) (hS : ∀ i ∈ D.places, ord i ∈ maxOrders e w)
    (hp : ∀ i ∈ D.places, PlaceAt e (ord i) (D.base i) (D.count i) t w x U) :
    (∏ m ∈ maxOrders e w, D.part ord m) ∣ e ^ d :=
  support_product_dvd hQ χ hi w hc x U hU D ord hS
    (fun i h => primitive_test hQ ht w x U (hS i h) (hp i h))


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
