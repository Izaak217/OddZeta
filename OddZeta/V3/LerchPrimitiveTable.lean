module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Small full-orbit factors checked by finite integer tests · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Primitive

open Finset


open ZMod Damping


/-- A divisor all of whose primes have exact order m. The gcd test
also checks that there is no earlier occurrence of any one prime. -/
abbrev Witness (p m n : ℕ) : Prop :=
  1 < n ∧ n ∣ p ^ m - 1 ∧ ∀ d : Fin m, 0 < d.val → Nat.Coprime n (p ^ d.val - 1)

/-- Numerical range left by the archimedean estimates. -/
abbrev Short (p m n : ℕ) : Prop := 4 * n < 25 * m ∧ (3 ≤ p → 3 * n < 16 * m)

/-- The complete list of full-orbit factors in the short range. -/
abbrev FullList (p m n : ℕ) : Prop :=
  (p = 2 ∧ ((m = 3 ∧ n = 7) ∨ (m = 4 ∧ n = 5) ∨ (m = 5 ∧ n = 31) ∨
    (m = 8 ∧ n = 17) ∨ (m = 12 ∧ n = 13) ∨ (m = 20 ∧ n = 41))) ∨
  (p = 3 ∧ ((m = 3 ∧ n = 13) ∨ (m = 4 ∧ n = 5) ∨ (m = 8 ∧ n = 41))) ∨
  (p = 5 ∧ m = 4 ∧ n = 13)

/-- A verified lower divisor on every remaining full orbit. The fallback
value is excluded by the finite test. -/
def trial (p m : ℕ) : ℕ :=
  match p with
  | 2 => match m with
    | 3 => 7
    | 4 => 5
    | 5 => 31
    | 7 => 127
    | 8 => 17
    | 9 => 73
    | 11 => 2047
    | 12 => 13
    | 13 => 8191
    | 15 => 151
    | 16 => 257
    | 20 => 41
    | 21 => 337
    | 24 => 241
    | 28 => 3277
    | 36 => 4033
    | 60 => 80581
    | _ => 1
  | 3 => match m with
    | 3 => 13
    | 4 => 5
    | 5 => 121
    | 7 => 1093
    | 8 => 41
    | 9 => 757
    | 12 => 73
    | 20 => 1181
    | 24 => 6481
    | _ => 1
  | 5 => match m with
    | 3 => 31
    | 4 => 13
    | 8 => 313
    | 12 => 601
    | _ => 1
  | 7 => match m with
    | 3 => 19
    | 4 => 25
    | 12 => 2353
    | _ => 1
  | 11 => match m with
    | 3 => 133
    | 4 => 61
    | _ => 1
  | 13 => match m with
    | 3 => 61
    | 4 => 85
    | _ => 1
  | 17 => match m with
    | 4 => 145
    | _ => 1
  | 19 => match m with
    | 4 => 181
    | _ => 1
  | _ => 1

/-- All claims tested here involve only natural powers, totients and gcds.
The last inequality excludes any extra factor larger than the order. -/
abbrev TrialTest (p m : ℕ) : Prop :=
  Witness p m (trial p m) ∧
    (Short p m (trial p m) → FullList p m (trial p m) ∧ 25 * m ≤ 4 * ((m + 1) * trial p m))

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1400000 in
set_option maxRecDepth 4096 in
/-- Exhaustive integer check of the lower divisors in the reduced range. -/
theorem trial_table : ∀ m : Fin 115, 3 ≤ m.val → m.val % 4 ≠ 2 →
    2 ^ m.val.totient < 25 * m.val ^ 2 →
      25 * m.val ^ 2 ≤ 20 ^ m.val.totient ∧
        ∀ p : Fin 20, p.val.Prime → p.val ^ m.val.totient < 25 * m.val ^ 2 →
          TrialTest p.val m.val := by
  unfold TrialTest Witness Short FullList
  decide +kernel


end OddZeta.V3.Lerch.Primitive
end

#lint+ docBlameThm
