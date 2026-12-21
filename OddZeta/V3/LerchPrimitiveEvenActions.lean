module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchPrimitiveRigidity
public import OddZeta.V3.LerchPrimitiveHalf
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Signed phase choices in the eleven even residual rows · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset
open scoped Classical

open ZMod Damping


variable {p M e : ℕ}

/-- Numerical and divisibility properties used by the two final estimates. -/
def EvenData (M e : ℕ) : Prop :=
  SmallGCD e (2 * M) ∧ e.Coprime (2 * M) ∧ 4 ∣ M ∧ 4 ≤ M ∧
  5 ≤ e ∧ 13 * M ≤ 12 * e ∧
  ∀ r : ZMod (2 * M), (r ≠ 0 → r.val.gcd (2 * M) ≤ M) ∧
    (r + (M : ZMod (2*M))).val % 4 = r.val % 4 ∧
    (r = 0 → r + (M : ZMod (2*M)) ≠ 0)

/-- Arithmetic checks for the residue geometry. -/
instance (M e : ℕ) [NeZero (2 * M)] : Decidable (EvenData M e) := by
  unfold EvenData
  infer_instance

/-- Two phase multipliers. The first exchanges the odd classes modulo
four, or its square exchanges antipodes there. Its action on the even
residues is always the same. The second has negative quadratic sign. -/
def EvenActions (p M e d d' : ℕ) (n : Bool) : Prop :=
  Transport p e (2 * M) d n ∧ Transport p e (2 * M) d' true ∧
  (∀ v : ZMod (2 * M), (4 ∣ v.val → v * (d : ZMod (2*M)) = v ∧
    v * (d' : ZMod (2*M)) = v) ∧
    (v.val % 4 = 2 → v * (d : ZMod (2*M)) = v + (M : ZMod (2*M))) ∧
    (v.val % 2 = 1 → (v * (d : ZMod (2*M))).val % 2 = 1 ∧
      (v * (d' : ZMod (2*M))).val % 2 = 1)) ∧
  ((∀ v : ZMod (2 * M), v.val % 2 = 1 → (v * (d : ZMod (2*M))).val % 4 ≠ v.val % 4) ∨
    (∀ v : ZMod (2 * M), v.val % 2 = 1 →
      v * (d : ZMod (2*M)) * (d : ZMod (2*M)) = v + (M : ZMod (2*M))))

/-- All phase actions are checked modulo the doubled conductor. -/
instance (p M e d d' : ℕ) [NeZero (2 * M)] (n : Bool) :
    Decidable (EvenActions p M e d d' n) := by
  unfold EvenActions
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
/-- The table includes both quadratic signs at the prime three and
the order-sixteen action at each of the small primes. -/
theorem EvenRows.data (h : EvenRows p M e) :
    EvenData M e ∧ ∃ d d' n, EvenActions p M e d d' n := by
  rcases h with ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩
  · exact ⟨by decide +kernel, 31, 21, false, by decide +kernel⟩
  · exact ⟨by decide +kernel, 31, 61, false, by decide +kernel⟩
  · exact ⟨by decide +kernel, 69, 69, true, by decide +kernel⟩
  · exact ⟨by decide +kernel, 79, 157, false, by decide +kernel⟩
  · exact ⟨by decide +kernel, 391, 781, false, by decide +kernel⟩
  · exact ⟨by decide +kernel, 1231, 821, false, by decide +kernel⟩
  · exact ⟨by decide +kernel, 1231, 2461, false, by decide +kernel⟩
  · exact ⟨by decide +kernel, 71, 101, false, by decide +kernel⟩
  · exact ⟨by decide +kernel, 31, 31, true, by decide +kernel⟩
  · exact ⟨by decide +kernel, 821, 821, true, by decide +kernel⟩
  · exact ⟨by decide +kernel, 79, 53, false, by decide +kernel⟩

end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
