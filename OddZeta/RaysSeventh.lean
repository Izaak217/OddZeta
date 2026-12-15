module

import Batteries.Tactic.Lint
public import OddZeta.RaysMain
public import OddZeta.RaysMinimum
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysSeventh · v0.3.1

The original seventh-order pair with common rational selection and denominator height.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Ray

open Filter Finset Curve Topology


open Witness Kernel PrimeLogs FreeStarts Approx Real

variable {T : RowTheory Gamma ℚ_[2]} {G : Finset (Option (Fin 2) × Option (Fin 2))}
    {δ ε : ℝ}

/-- The ordinary coordinate needs no denominator test. The polynomial
coordinate uses the reduced denominator of the actual corrected fraction. -/
def seventhDen (n : ℕ) : Fin 2 → ℤ → ℕ :=
  ![fun _ => 1,correctedDen 4 1 0 n]

/-- Exact integer centers in the opening example. -/
def seventhCenter (n : ℕ) : Fin 2 → ℕ :=
  ![1,SingleRow.center 7 2 n]

/-- Required logarithmic rates in the opening example. -/
def seventhRate : Fin 2 → ℝ := ![0,14 + 4 * log 2]

/-- The binary filter is sparse on these exact corrections and centers. -/
theorem seventh_sparse :
    Sparse (fun n i => FreeStarts.seventh n i 0) seventhDen seventhCenter := by
  apply sparse_of_orders
  intro i
  fin_cases i
  · exact .inl ⟨fun _ _ => rfl,fun _ => rfl⟩
  · exact .inr (SingleRow.signed_orders (by decide : 0 < 4) one_pos 0
      (fun n => round (gridPhase 4 0 n)))

/-- Neither center vanishes. -/
theorem seventh_pos (i : Fin 2) : ∀ᶠ n : ℕ in atTop, 0 < seventhCenter n i := by
  fin_cases i
  · exact Eventually.of_forall fun _ => one_pos
  · exact Eventually.of_forall (SingleRow.center_pos (by decide : 1 ≤ 2) 7)

/-- The B = 2 height constant asserted in the introduction. -/
theorem seventh_limit (i : Fin 2) :
    Tendsto (fun n : ℕ => Real.log (seventhCenter n i) / n) atTop (𝓝 (seventhRate i)) := by
  fin_cases i
  · simp [seventhCenter,seventhRate]
  · have h := center_two 7
    norm_num at h
    exact h

/-- The opening pair with every graph, exact parts and all pertinent
height requirements. The rational substitution uses the common index 2n. -/
theorem seventh_weighted (C : CoordinateSubspace) (E : IntegralExtension.Input T)
    (test : T.DualTest) (S : Finset Nat.Primes)
    (hG : ∀ e ∈ G, e.1 ≠ e.2) (hδ : 0 < δ) (hε : 0 < ε) :
    RealSelected G S FreeStarts.seventh seventhDen seventhCenter seventhRate δ ε ∧
    Selected G S FreeStarts.seventh seventhTrial seventhDen seventhCenter seventhRate δ ε := by
  have hi (i : Fin 2) : PhaseData (fun n => FreeStarts.seventh n i 0) (slopes i)
      (togetherB i) (togetherC i) := by
    simp_rw [seventh_initial]
    exact together_data E.rows (T.dual_iff.mp test) i
  have hlin := slopes_linear E.rows (T.dual_iff.mp test)
  have hf := seventh_free C E.rows (T.dual_iff.mp test) S
  exact ⟨real_common C hi hlin hG seventh_sparse seventh_pos seventh_limit hf hδ hε,
    common_graph C hi hlin (fun i => seventh_error i 2) hG seventh_sparse seventh_pos
      seventh_limit hf hδ hε⟩

end OddZeta.Asym.Ray
end

#lint+ docBlameThm
