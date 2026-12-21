module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixHeights
public import OddZeta.RaysExecutable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixMachine · v3.0.0

Executable rational search with arbitrary prescribed rational enclosures.
-/

@[expose] public section

section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

open Asym.Ray

/-- The oracle returns both rational endpoints for the requested precision. -/
abbrev Enclosure := ℕ → ℚ × ℚ

/-- Precision d requests a bracket of width at most 1/d. -/
def Brackets (x : ℝ) (e : Enclosure) : Prop :=
  ∀ d : ℕ, 0 < d → ((e d).1:ℝ) ≤ x ∧ x ≤ ((e d).2:ℝ) ∧
    (e d).2 - (e d).1 ≤ 1/(d:ℚ)

variable {ι : Type}

/-- Only ordinary coordinates use the supplied enclosures. -/
def Encloses (l : ι → Coordinate) (e : ι → Enclosure) : Prop :=
  ∀ i x, l i = .inr x → Brackets x (e i)

/-- Computable instructions for one coordinate, containing no real input. -/
abbrev Code := (Nat.Primes × {k : ℕ // 0 < k}) ⊕ Enclosure

/-- Replace the actual real slope by its rational oracle. -/
def encode : Coordinate → Enclosure → Code
  | .inl f, _ => .inl f
  | .inr _, e => .inr e

/-- Replace every ordinary coordinate by its rational oracle. -/
def program (l : ι → Coordinate) (e : ι → Enclosure) (i : ι) : Code :=
  encode (l i) (e i)

/-- The grid base, defaulting to the smallest prime for ordinary entries. -/
def gridBase : Code → ℕ
  | .inl (p,_) => p.val
  | .inr _ => 2

/-- The trial phase uses the common comparison index on each signed grid
and the left endpoint at precision n⁴ for each ordinary slope. -/
def estimate : Code → ℕ → ℕ → ℚ
  | .inl (p,k) => Executable.gridTrial k.val (p.val-1)
  | .inr e => fun _ n => (n:ℚ) * (e (n^4)).1

/-- The exact signed-grid denominator via the finite rational recurrence. -/
def testedDen : Code → ℕ → ℤ → ℕ
  | .inl (p,k) => Executable.gridDen k.val (p.val-1)
  | .inr _ => fun _ _ => 1

/-- Integer center used in the computable binary test. -/
def testedCenter : Code → ℕ → ℕ
  | .inl (p,k) => SingleRow.center (k.val+3) p.val
  | .inr _ => fun _ => 1

/-- The denominator tested on the encoded coordinate is the true denominator. -/
theorem testedDen_eq (a : Coordinate) (e : Enclosure) :
    testedDen (encode a e) = denominator a := by
  rcases a with ⟨p,k⟩|x
  · exact Executable.gridDen_eq k.val (p.val-1)
  · rfl

/-- The integer center is preserved by coding. -/
theorem testedCenter_eq (a : Coordinate) (e : Enclosure) :
    testedCenter (encode a e) = heightCenter a := by
  rcases a with ⟨p,k⟩|x <;> rfl

variable [Fintype ι]

/-- Comparison uses the largest of the actual grid parameters. -/
def comparison (c : ι → Code) : ℕ :=
  max 2 (univ.sup fun i => gridBase (c i))

/-- Computed rational trial table. -/
def trials (c : ι → Code) (n : ℕ) (i : ι) : ℚ :=
  estimate (c i) (comparison c) n

variable [Nonempty ι]

/-- Exact finite search, with zero returned if the finite list is empty. -/
def choose (c : ι → Code) (G : Finset (Option ι × Option ι)) (S : Finset Nat.Primes)
    (X D : ℕ) (P : ι → ℕ) : ℕ :=
  Witness.select G S (trials c) (fun n i => testedDen (c i) n)
    (fun n i => testedCenter (c i) n) X D P

/-- Return both the row and all corrections on the same rational data. -/
def output (c : ι → Code) (G : Finset (Option ι × Option ι)) (S : Finset Nat.Primes)
    (X D : ℕ) (P : ι → ℕ) : ℕ × (ι → ℤ) :=
  let n := choose c G S X D P
  (n,corrections (trials c) n)

/-- Exact agreement of the executable and mathematical selectors. -/
theorem choose_eq (l : ι → Coordinate) (e : ι → Enclosure)
    (G : Finset (Option ι × Option ι)) (S : Finset Nat.Primes)
    (X D : ℕ) (P : ι → ℕ) :
    choose (program l e) G S X D P =
      Witness.select G S (trials (program l e)) (fun n i => denominator (l i) n)
        (fun n i => heightCenter (l i) n) X D P := by
  simp only [choose,program,testedDen_eq,testedCenter_eq]

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
