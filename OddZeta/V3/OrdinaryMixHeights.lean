module

import Batteries.Tactic.Lint
public import OddZeta.RaysMain
public import OddZeta.V3.OrdinaryMixBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixHeights · v3.0.0

Signed-grid height tests for each actual initial phase.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

open Asym.Ray Kernel PrimeLogs

variable {ι : Type}

/-- The exact denominator test in a mixed family, vacuous for ordinary coordinates. -/
def denominator : Coordinate → ℕ → ℤ → ℕ
  | .inl (p,k) => correctedDen k.val (p.val-1) 0
  | .inr _ => fun _ _ => 1

/-- The exact integer center at which the denominator is tested. -/
def heightCenter : Coordinate → ℕ → ℕ
  | .inl (p,k) => SingleRow.center (k.val+3) p.val
  | .inr _ => fun _ => 1

/-- The target logarithmic height of the polynomial coordinate. -/
def heightRate : Coordinate → ℝ
  | .inl (p,k) => gridRate k.val p.val
  | .inr _ => 0

/-- All integer centers are positive even before the asymptotic regime. -/
theorem heightCenter_pos (i : Coordinate) (n : ℕ) : 0 < heightCenter i n := by
  rcases i with (⟨p,k⟩ | s)
  · exact SingleRow.center_pos p.property.pos (k.val+3) n
  · exact one_pos

/-- The unconditional height limit of the rationally computable centers. -/
theorem heightCenter_limit (i : Coordinate) :
    Tendsto (fun n : ℕ => Real.log (heightCenter i n) / n) atTop (𝓝 (heightRate i)) := by
  rcases i with (⟨p,k⟩ | s)
  · exact SingleRow.center_limit p.property.two_le (k.val+3)
  · simp [heightCenter,heightRate]


/-- All height tests are sparse for the actual signed polynomial corrections.
Ordinary coordinates have a vacuous height test. -/
theorem sparse (l : ι → Coordinate) :
    Sparse (fun n i => values l n i 0)
      (fun n i => denominator (l i) n) (fun n i => heightCenter (l i) n) := by
  apply sparse_of_orders
  intro i
  unfold values
  generalize l i = j
  rcases j with (⟨p,k⟩ | x)
  · right
    have hh := actual_orders (prev_pos p) k.property
    rw [localOrders,Nat.sub_add_cancel p.property.pos] at hh
    exact hh
  · exact .inl ⟨fun _ _ => rfl,fun _ => rfl⟩

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
