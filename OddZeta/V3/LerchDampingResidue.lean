module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingProduct
public import OddZeta.V3.CharacterDistribution
public import OddZeta.V3.LerchBoundaryReduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Isolation of one phase label at a primitive place · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open ZMod

variable {e m M Q : ℕ} [NeZero Q]

/-- The root of unity obtained on raising a lift to the rotation order. -/
def label (e : ℕ) (b : ZMod Q) : ℂ := stdAddChar b ^ e

/-- The order of a phase after quotienting by the rotations. -/
def labelOrder (e : ℕ) (b : ZMod Q) : ℕ := orderOf (label e b)

/-- A label is an algebraic integer and can be reduced at any finite place. -/
def integralLabel (e : ℕ) (b : ZMod Q) : Boundary.Integers :=
  ⟨label e b, by
    apply IsIntegral.of_pow (NeZero.pos Q)
    rw [label, ← pow_mul, Nat.mul_comm, pow_mul, phase_pow_period, one_pow]
    exact isIntegral_one⟩

/-- The integral lift satisfies the same order equation. -/
theorem label_pow (e : ℕ) (b : ZMod Q) :
    integralLabel e b ^ labelOrder e b = 1 := by
  apply Subtype.ext
  exact pow_orderOf_eq_one (label e b)

/-- Label orders are positive divisors of M, even before minimality of M. -/
theorem label_order_dvd (hQ : Q = e * M) (b : ZMod Q) : labelOrder e b ∣ M := by
  apply orderOf_dvd_of_pow_eq_one
  rw [label, ← pow_mul, ← hQ, phase_pow_period]

variable [NeZero e]

/-- A rotation indexed by j gives exactly the j-th standard phase. -/
theorem orbit_phase (hQ : Q = e * M) (b : ZMod Q) (j : ZMod e) :
    stdAddChar (orbitPoint M b j) = stdAddChar b * stdAddChar j := by
  have : NeZero M := ⟨fun h => NeZero.ne Q (by rw [hQ, h, mul_zero])⟩
  rw [Nat.mul_comm] at hQ
  subst Q
  rw [orbitPoint, AddChar.map_add_eq_mul, Character.Distribution.phase_mul,
    ZMod.natCast_zmod_val]

/-- Equal labels are precisely complete orbits under rotation. -/
theorem same_label (hQ : Q = e * M) (b i : ZMod Q) :
    label e i = label e b ↔ i ∈ Set.range (orbitPoint (e := e) M b) := by
  constructor
  · intro h
    have hn : stdAddChar b ≠ 0 := norm_ne_zero_iff.mp (by rw [phase_norm]; exact one_ne_zero)
    have hp : (stdAddChar i / stdAddChar b) ^ e = 1 := by
      rw [div_pow, ← label, h, label, div_self (pow_ne_zero _ hn)]
    obtain ⟨j, hj, _⟩ := phase_unique hp
    refine ⟨j, injective_stdAddChar ?_⟩
    rw [orbit_phase hQ, hj, mul_div_cancel₀ _ hn]
  · rintro ⟨j, rfl⟩
    rw [label, orbit_phase hQ, mul_pow, phase_pow_period, mul_one]
    rfl

/-- A place selected at a nonzero label of maximal order sees no nonzero
coefficient outside its rotation orbit. No full Galois orbit of coefficients
is required. -/
theorem isolate {F : Type} [Field F] (ρ : Boundary.Integers →+* F)
    (hQ : Q = e * M) (w : ZMod Q → ℂ) (b : ZMod Q)
    (hb : labelOrder e b = m) (hord : orderOf (ρ (integralLabel e b)) = m)
    (hgood : (m : F) ≠ 0)
    (hmax : ∀ i, w i ≠ 0 → m ∣ labelOrder e i → labelOrder e i = m)
    {i : ZMod Q} (hi : w i ≠ 0) (he : ρ (integralLabel e i) = ρ (integralLabel e b)) :
    i ∈ Set.range (orbitPoint (e := e) M b) := by
  have hd : m ∣ labelOrder e i := by
    rw [← hord, ← he]
    exact orderOf_dvd_of_pow_eq_one (by rw [← map_pow, label_pow, map_one])
  have h₁ : integralLabel e i ^ m = 1 := by rw [← hmax i hi hd, label_pow]
  have h₂ : integralLabel e b ^ m = 1 := by rw [← hb, label_pow]
  have hh := Boundary.distinct ρ hgood h₁ h₂ he
  exact (same_label hQ b i).mp (congrArg Subtype.val hh)


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
