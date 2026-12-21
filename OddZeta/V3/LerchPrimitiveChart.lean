module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Coordinates at a period coprime to the doubled conductor · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {e L Q : ℕ} [NeZero e] {q : Nat.Primes}

/-- A faithful rotation frequency together with its coprime residue
coordinate. L is twice the conductor lcm. -/
structure Chart (e L Q : ℕ) [NeZero e] where
  /-- Factorization of the total level. -/
  full : Q = e * L
  /-- Available on every remaining short-table row. -/
  coprime : e.Coprime L
  /-- The rotation character. -/
  χ : AddChar (ZMod e) ℂ
  /-- Its exact order is e. -/
  faithful : Function.Injective χ
  /-- A representative of the chosen frequency. -/
  s : ZMod e
  /-- Its numerical value. -/
  phase : stdAddChar s = χ 1

namespace Chart

variable (C : Chart e L Q)

/-- The Chinese remainder coordinates on the complete phase group. -/
def crt : ZMod Q ≃+* ZMod e × ZMod L := by
  rw [C.full]
  exact ZMod.chineseRemainder C.coprime

/-- Projection to the frequency coordinate. -/
def first : ZMod Q →+* ZMod e := (RingHom.fst _ _).comp C.crt.toRingHom

/-- Projection to the residue coordinate. -/
def last : ZMod Q →+* ZMod L := (RingHom.snd _ _).comp C.crt.toRingHom

/-- The unique possible active frequency over each residue. -/
def lift (r : ZMod L) : ZMod Q := C.crt.symm (C.s, r)

/-- The lifted frequency has the chosen character. -/
theorem first_lift (r : ZMod L) : C.first (C.lift r) = C.s :=
  congrArg Prod.fst (C.crt.apply_symm_apply (C.s, r))

/-- The lifted frequency has the specified residue. -/
theorem last_lift (r : ZMod L) : C.last (C.lift r) = r :=
  congrArg Prod.snd (C.crt.apply_symm_apply (C.s, r))

/-- The two coordinates identify a full frequency. -/
theorem ext {v v' : ZMod Q} (h : C.first v = C.first v') (h' : C.last v = C.last v') :
    v = v' := C.crt.injective (Prod.ext h h')

/-- The lift is an inverse on the entire chosen frequency. -/
theorem lift_last {v : ZMod Q} (h : C.first v = C.s) : C.lift (C.last v) = v :=
  C.ext ((C.first_lift _).trans h.symm) (C.last_lift _)

/-- The first character is precisely the phase obtained by multiplying
the full frequency by L. -/
theorem char_first [NeZero Q] (v : ZMod Q) : stdAddChar (C.first v) = stdAddChar ((L : ZMod Q) * v) := by
  have ht : C.first v = (v.val : ZMod e) := by rw [← map_natCast C.first, natCast_zmod_val]
  rw [ht, ← Nat.smul_one_eq_cast, AddChar.map_nsmul_eq_pow,
    ← rotation_generator C.full, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, natCast_zmod_val,
    mul_comm]

/-- The divisor attached to a frequency represented as a unit times
a divisor of the level is the ordinary gcd of its residue. -/
theorem divisor [NeZero L] (u : (ZMod Q)ˣ) {g : ℕ} (hg : g ∣ L) :
    (C.last (u.val * g)).val.gcd L = g := by
  let a := C.last u.val
  have ha : a.val.Coprime L := ZMod.val_coe_unit_coprime (u.isUnit.map C.last).unit
  have he : C.last (u.val * g) = ((a.val * g : ℕ) : ZMod L) := by
    rw [map_mul, map_natCast, Nat.cast_mul, natCast_zmod_val]
  rw [he, val_natCast, ← Nat.gcd_rec, Nat.gcd_comm]
  exact Nat.gcd_mul_of_coprime_of_dvd ha hg

variable [NeZero Q]

/-- A logarithm-kernel vector on the chosen frequency. -/
structure Solution (C : Chart e L Q) (q : Nat.Primes) where
  /-- Complete coefficient array. -/
  w : ZMod Q → ℂ
  /-- The frequency law. -/
  eigen : Eigen L C.χ w
  /-- The logarithmic equations. -/
  kernel : Kernel q e w

namespace Solution

variable {C : Chart e L Q} (S : C.Solution q)

/-- Fourier coordinates in the residue variable. -/
def V (r : ZMod L) : ℂ := W S.w (C.lift r)

/-- Only the chosen frequency can contribute. -/
theorem active {v : ZMod Q} (h : W S.w v ≠ 0) : C.first v = C.s := by
  apply injective_stdAddChar
  rw [C.char_first, C.phase, frequency_character C.χ S.w S.eigen h]

/-- Recover the residue coordinate at any active first coordinate. -/
theorem value {v : ZMod Q} (h : C.first v = C.s) : W S.w v = S.V (C.last v) := by
  rw [V, C.lift_last h]

/-- Vanishing on the short residue group implies vanishing on the full level. -/
theorem zero (h : ∀ r, S.V r = 0) : S.w = 0 := by
  apply W_inj
  intro v
  by_contra hn
  exact hn ((S.value (S.active hn)).trans (h _))

/-- A nonzero vector has a nonzero residue with a large gcd. -/
theorem large [NeZero L] (h : S.w ≠ 0) :
    ∃ r : ZMod L, S.V r ≠ 0 ∧ 8 * e < 25 * (r.val.gcd L) ∧
      (3 ≤ q.val → 3 * e < 8 * (r.val.gcd L)) := by
  obtain ⟨g, u, _, hd, _, h₁, h₂, hn, _⟩ :=
    S.kernel.maximum C.full S.eigen C.faithful h
  exact ⟨C.last (u.val * g), by rwa [← S.value (S.active hn)],
    by rw [C.divisor u hd]; exact h₁, by rw [C.divisor u hd]; exact h₂⟩

end Solution
end Chart


end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
