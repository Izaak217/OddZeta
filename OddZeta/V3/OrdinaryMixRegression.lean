module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixExample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixRegression · v3.0.0

Small exact regression checks for the rational selector, reduced in the kernel.
-/

@[expose] public section

section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace AlgebraicExample

/-- Exact rational endpoints produced by a millionth-precision request. -/
theorem sqrtTwo_million :
    sqrtTwo 1000000 = (1414213/1000000,707107/500000) := by decide +kernel

/-- A small mixed block at order five, base two. The ordinary entry has
denominator two and the grid entry uses the signed correction. -/
theorem orderFive :
    fractions ⟨2,Nat.prime_two⟩ ⟨2,by decide⟩ 2 =
      (2,3/2,870817/839808) := by decide +kernel

/-- The selected denominator is within the exact binary interval. -/
theorem orderFive_band :
    band 2 839808 (SingleRow.center 5 2 2) := by decide +kernel

/-- An early block may have no admissible output. No positive onset
threshold for the independent order-seven example is inferred. -/
theorem orderSeven_empty :
    (solve ⟨2,Nat.prime_two⟩ ⟨4,by decide⟩ 2).1 = 0 := by decide +kernel

end AlgebraicExample

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
