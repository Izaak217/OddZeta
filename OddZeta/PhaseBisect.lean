module

import Batteries.Tactic.Lint
public import OddZeta.PhaseBisectBlock
public import OddZeta.PhaseBisectActual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseBisect · v0.3.1

Complete exact phase search with local correctness and dyadic height bounds.
-/

@[expose] public section

section
namespace OddZeta.Search.Phase.Bisect

open Finset

/-- The actual continued-fraction seed, every reached state and every required
score difference have dyadic height exponents linear in the input height. -/
theorem Signal.Bounded.algorithm_bits {f : Signal} {k X : ℕ}
    (h : f.Bounded k) (hx : X ≤ 2^k) (hX : 0 < X) :
    (∀ w, Reachable X f.α w → w.q ≤ 2^k ∧ w.p ≤ 2^k ∧
      |(w.a:ℚ)| ≤ 2^(k+k+1) ∧ |(w.b:ℚ)| ≤ 2^(k+k+1) ∧
      Short k w.r ∧ Short k w.s ∧ w.r.den ∣ f.α.den ∧ w.s.den ∣ f.α.den) ∧
    (let qa := approximate X f.α
     ∀ j ∈ f.labels qa.1, ∀ d : ℕ, d ≤ 9 → ∀ t : ℕ, t ≤ 2*X+1 →
      let v := (delta^[d] (f.score qa.1 qa.2 j)) t
      v.den ≤ 2^(512*(23*Signal.scale k+14)) ∧ v.num.natAbs ≤ 2^(1024*(23*Signal.scale k+14))) :=
  ⟨fun _ hw => hw.bits hX hx h.linear,h.search_bits hx hX⟩

/-- Specialize to the manuscript's dyadic search with X = 2^d.
All offsets through d+1 use the exact coefficients at that same block size. -/
theorem dyadic_bits :
    ∃ C : ℕ, ∀ d e : ℕ, e ≤ d+1 →
      ArithmeticBounds (signal (d+1) e) (2^d) (C*(d+2)) := by
  obtain ⟨C,hC⟩ := signal_algorithm_bits
  exact ⟨C,fun d e he => hC (d+1) e (2^d) he (by positivity)
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))⟩

end OddZeta.Search.Phase.Bisect
end

#lint+ docBlameThm
