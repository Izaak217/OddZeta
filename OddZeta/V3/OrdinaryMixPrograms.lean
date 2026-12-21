module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixOpening
public import OddZeta.V3.OrdinaryMixCleared
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixPrograms · v3.0.0

The actual finite row and its rational fractions for any certified
list of programs, with the ordinary edges constructed from code alone.
-/

@[expose] public section

section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Examples

variable {ι : Type} {l : ι → Coordinate} {c : ι → Code} {d : ℕ}

/-- Every coordinate has the correct tag and rational sampling routine. -/
def Valid (l : ι → Coordinate) (c : ι → Code) : Prop :=
  ∃ e, Encloses l e ∧ c = program l e

variable [Fintype ι] [DecidableEq ι]

/-- The reduction edges constructed from executable instructions. -/
def edges (c : ι → Code) : Finset (Option ι × Option ι) :=
  (univ.filter fun i => (c i).isRight).image fun i => (none,some i)

/-- The program tests precisely the graph of the mathematical problem. -/
theorem edges_eq (l : ι → Coordinate) (e : ι → Enclosure) :
    edges (program l e) = graph l := by
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have h := (mem_filter.mp hi).2
    rcases he : l i with p|x
    · simp [program,he,encode] at h
    exact ordinary_edge he
  intro hz
  obtain ⟨i,hi,rfl⟩ := graph_entry hz
  refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
  rcases he : l i with p|x
  · simp [he] at hi
  simp [program,he,encode]

variable [Nonempty ι]

/-- Solve an integer block without using real numbers or a stopping threshold. -/
def solve (c : ι → Code) (X : ℕ) : ℕ × (ι → ℤ) :=
  output c (edges c) ∅ X 1 (fun _ => 1)

/-- Read the selected index together with all the corrected rational fractions. -/
def fractions (c : ι → Code) (X : ℕ) : ℕ × (ι → ℚ) :=
  let z := solve c X
  (z.1,fun i => fraction (c i) z.1 0 (z.2 i))

/-- The routine returns the actual mathematical fractions for every X. -/
theorem Valid.fractions_eq (h : Valid l c) (X : ℕ) :
    fractions c X = ((solve c X).1,fun i =>
      corrected (l i) (solve c X).1 0 ((solve c X).2 i)) := by
  obtain ⟨e,_,rfl⟩ := h
  unfold fractions
  simp only [program,fraction_eq]

/-- The common index, error and height rates of the actual executable
output, including the exponential cleared error. -/
theorem Selected.programs (h : Selected d l) (hc : Valid l c) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, Row d l X ε (solve c X) ∧ Cleared l ε (solve c X) := by
  obtain ⟨e,he',rfl⟩ := hc
  unfold solve
  rw [edges_eq]
  filter_upwards [h.algorithm e he' _ he,(h.cleared he).2 e he'] with X hr hx
  exact ⟨hr,hx.2⟩

end Examples

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
