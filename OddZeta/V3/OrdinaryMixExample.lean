module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixMain
public import OddZeta.V3.OrdinaryMixAlgebraic
public import OddZeta.V3.OrdinaryMixSqrtTwo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixExample · v3.0.0

The algebraic ordinary example with a genuine polynomial grid and an index edge.
-/

@[expose] public section

section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

open Asym.Ray

namespace AlgebraicExample

variable (p : Nat.Primes) (k : {k : ℕ // 0 < k})

/-- The ordinary slope is algebraic irrational. The second coordinate
can be any admissible prime grid. -/
noncomputable def labels : Option Unit → Coordinate :=
  extend (.inl (p,k)) (fun _ => .inr (Real.sqrt 2))

/-- A single edge requires the ordinary rational fraction to be reduced. -/
def graph : Finset (Option (Option Unit) × Option (Option Unit)) :=
  {(none,some (some ()))}

/-- Explicit rational input, independent of the true phases. -/
def code : Option Unit → Code
  | none => .inl (p,k)
  | some _ => .inr sqrtTwo

/-- The finite algorithm with empty prescribed prime set. -/
def solve (X : ℕ) : ℕ × (Option Unit → ℤ) :=
  output (code p k) graph ∅ X 1 (fun _ => 1)

/-- Read the common index and both fractions by rational arithmetic. -/
def fractions (X : ℕ) : ℕ × ℚ × ℚ :=
  let z := solve p k X
  (z.1,fraction (code p k (some ())) z.1 0 (z.2 (some ())),
    fraction (code p k none) z.1 0 (z.2 none))

/-- No hidden transcendence condition is needed for the ordinary slope. -/
theorem inputs :
    Periods (labels p k) ∧ InitialLI (labels p k) ∧
      Encloses (labels p k) (fun _ => sqrtTwo) := by
  obtain ⟨hp,hi⟩ := algebraic_grid (x := fun _ : Unit => Real.sqrt 2)
    (fun _ => sqrtTwo_algebraic) sqrtTwo_inputs.2.1 p k
  refine ⟨hp,hi,?_⟩
  rintro (_|i) x he
  · cases he
  · cases he
    exact sqrtTwo_brackets

/-- The actual mixed search is certified, including a reduced ordinary
fraction, for all sufficiently large integers. -/
theorem certified (C : CoordinateSubspace) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      Certificate graph ∅ (labels p k) X 1 (fun _ => 1) ε (solve p k X) ∧
      (fractions p k X).2.1.den = (fractions p k X).1 ∧
      |Real.log (fractions p k X).2.2.den / (fractions p k X).1 - gridRate k.val p.val| < ε := by
  obtain ⟨hL,hi,he⟩ := inputs p k
  have hg : ∀ z ∈ graph, z.1 ≠ z.2 := by simp [graph]
  have ht := computed_rows C hL hi he ∅ hg one_pos hε
  have heq : program (labels p k) (fun _ => sqrtTwo) = code p k := by
    funext i
    cases i <;> rfl
  filter_upwards [ht] with X hx
  have h := hx 1 (by simp [sPart]) (fun _ => 1) (fun _ => by simp [sPart])
    (by simp [coprimeOn,graph]) (by simp [localMass])
  rw [heq] at h
  have hs : Certificate graph ∅ (labels p k) X 1 (fun _ => 1) ε (solve p k X) := h
  refine ⟨hs,?_,?_⟩
  · exact hs.ordinary (i := some ()) (x := Real.sqrt 2) rfl (Or.inl (by simp [graph]))
  · let n := (solve p k X).1
    let a := (solve p k X).2 none
    have hc := (hs.grid (i := none) (p := p) (k := k) rfl).2.2
    change |Real.log (fraction (encode (.inl (p,k)) sqrtTwo) n 0 a).den/n - gridRate k.val p.val| < ε
    rw [fraction_eq]
    exact hc

end AlgebraicExample

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
