module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveTraces
public import OddZeta.V3.CharacterEmbeddings
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous cyclotomic action and the radical sign · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


open Ordinary

variable {d N : ℕ} [NeZero N] {σ : Gamma}

/-- One automorphism realizes the power action at every dividing level. -/
theorem exists_multiplier (h : d.Coprime N) :
    ∃ σ : Gamma, ∀ m : ℕ, [NeZero m] → m ∣ N → Multiplier σ m d := by
  let u := ((ZMod.isUnit_iff_coprime d N).mpr h).unit
  refine ⟨Character.Kummer.embedding u, fun m _ hm i => ?_⟩
  have he : (ZMod.unitsMap hm u).val = (d : ZMod m) := by
    change ZMod.castHom hm (ZMod m) (d : ZMod N) = _
    rw [map_natCast]
  rw [← he]
  exact Character.Kummer.embedding_phase hm u i

/-- The residue patterns cutting out each real quadratic character. -/
def Pattern (q d : ℕ) (negative : Bool) : Prop :=
  (q = 2 ∧ (if negative then (d : ZMod 8) = 3 ∨ (d : ZMod 8) = 5
    else (d : ZMod 8) = 1 ∨ (d : ZMod 8) = 7)) ∨
  (q = 3 ∧ (if negative then (d : ZMod 12) = 5 ∨ (d : ZMod 12) = 7
    else (d : ZMod 12) = 1 ∨ (d : ZMod 12) = 11)) ∨
  (q = 5 ∧ (if negative then (d : ZMod 5) = 2 ∨ (d : ZMod 5) = 3
    else (d : ZMod 5) = 1 ∨ (d : ZMod 5) = 4))

/-- The finite tests use the explicit residue pattern. -/
instance (q d : ℕ) (negative : Bool) : Decidable (Pattern q d negative) := by
  unfold Pattern
  infer_instance

/-- The modulus of the real quadratic character on the remaining rows. -/
def level (q : ℕ) : ℕ := if q = 2 then 8 else if q = 3 then 12 else 5

/-- The sign as an element of the algebraic coefficient field. -/
def sign (n : Bool) : AlgNumbers := if n then -1 else 1

omit [NeZero N] in
/-- Realize the quadratic character by its short cyclotomic trace. -/
theorem Pattern.trace {q : ℕ} {n : Bool} (h : Pattern q d n)
    (hh : ∀ m : ℕ, [NeZero m] → m ∣ N → Multiplier σ m d)
    (hl : level q ∣ N) :
    ∃ y : AlgNumbers, y ^ 2 = q ∧ σ y = sign n * y := by
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨rfl,h⟩
  · refine ⟨y₂, by simpa using sq_two, ?_⟩
    have H : Multiplier σ 8 d := hh 8 hl
    rw [y₂, map_add, H _, H _]
    cases n
    · change (d : ZMod 8) = 1 ∨ (d : ZMod 8) = 7 at h
      rcases h with h | h
      · rw [h, mul_one, mul_one, show sign false = 1 from rfl, one_mul]
      · rw [h, one_mul, show (7 : ZMod 8) * 7 = 1 by decide,
          show sign false = 1 from rfl, one_mul, add_comm (ph (7 : ZMod 8))]
    · change (d : ZMod 8) = 3 ∨ (d : ZMod 8) = 5 at h
      have ha : ph (3 : ZMod 8) = -ph (7 : ZMod 8) :=
        ph_sign (4 : ZMod 8) (by decide) (by decide) 7
      have hb : ph (5 : ZMod 8) = -ph (1 : ZMod 8) :=
        ph_sign (4 : ZMod 8) (by decide) (by decide) 1
      rw [show sign true = -1 from rfl]
      rcases h with h | h
      · rw [h, one_mul, show (7 : ZMod 8) * 3 = 5 by decide, ha, hb]
        ring
      · rw [h, one_mul, show (7 : ZMod 8) * 5 = 3 by decide, ha, hb]
        ring
  · refine ⟨y₃, by simpa using sq_three, ?_⟩
    have H : Multiplier σ 12 d := hh 12 hl
    rw [y₃, map_add, H _, H _]
    cases n
    · change (d : ZMod 12) = 1 ∨ (d : ZMod 12) = 11 at h
      rcases h with h | h
      · rw [h, mul_one, mul_one, show sign false = 1 from rfl, one_mul]
      · rw [h, one_mul, show (11 : ZMod 12) * 11 = 1 by decide,
          show sign false = 1 from rfl, one_mul, add_comm (ph (11 : ZMod 12))]
    · change (d : ZMod 12) = 5 ∨ (d : ZMod 12) = 7 at h
      have ha : ph (5 : ZMod 12) = -ph (11 : ZMod 12) :=
        ph_sign (6 : ZMod 12) (by decide) (by decide) 11
      have hb : ph (7 : ZMod 12) = -ph (1 : ZMod 12) :=
        ph_sign (6 : ZMod 12) (by decide) (by decide) 1
      rw [show sign true = -1 from rfl]
      rcases h with h | h
      · rw [h, one_mul, show (11 : ZMod 12) * 5 = 7 by decide, ha, hb]
        ring
      · rw [h, one_mul, show (11 : ZMod 12) * 7 = 5 by decide, ha, hb]
        ring
  · refine ⟨y₅, by simpa using sq_five, ?_⟩
    have H : Multiplier σ 5 d := hh 5 hl
    rw [y₅, map_add, map_one, map_mul, map_ofNat, map_add, H _, H _]
    cases n
    · change (d : ZMod 5) = 1 ∨ (d : ZMod 5) = 4 at h
      rcases h with h | h
      · rw [h, mul_one, mul_one, show sign false = 1 from rfl, one_mul]
      · rw [h, one_mul, show (4 : ZMod 5) * 4 = 1 by decide,
          show sign false = 1 from rfl, one_mul, add_comm (ph (4 : ZMod 5))]
    · change (d : ZMod 5) = 2 ∨ (d : ZMod 5) = 3 at h
      rw [show sign true = -1 from rfl]
      rcases h with h | h
      · rw [h, one_mul, show (4 : ZMod 5) * 2 = 3 by decide]
        linear_combination 2 * five_sum
      · rw [h, one_mul, show (4 : ZMod 5) * 3 = 2 by decide]
        linear_combination 2 * five_sum

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
