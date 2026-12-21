module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixSharp
public import OddZeta.V3.OrdinaryMixZeta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixOpening · v3.0.0

The opening maximum, including its precise nonzero and coprimality
conditions, with an arbitrary set of allowed delays containing the initial start.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Examples

open Asym.Ray

/-- Maximum cost in the opening display, at starts n + e. -/
def openingCosts (X : ℝ) (D : Set ℕ) : Set ℝ :=
  {u | ∃ n : ℕ, X ≤ n ∧ (n:ℝ) < 2*X ∧ ∃ e ∈ D, ∃ b a : ℤ,
    Nat.Coprime b.natAbs n ∧ a ≠ 0 ∧
      u = max |(n:ℝ)*zetaReal 7 - b| |ray 4 1 n e - a|}

/-- The finite maximum for two entries is the binary maximum. -/
theorem max_pair (x : Fin 2 → ℝ) : maxCost x = max (x 0) (x 1) := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact max_le (le_sup' x (mem_univ 0)) (le_sup' x (mem_univ 1))

/-- Read one ordinary index off a graph edge. -/
theorem graph_entry {ι : Type} [Fintype ι] {l : ι → Coordinate}
    {z : Option ι × Option ι} (h : z ∈ graph l) :
    ∃ i, (l i).isRight ∧ z = (none,some i) := by
  classical
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact ⟨i,(mem_filter.mp hi).2,rfl⟩

/-- Only the ordinary fraction must be reduced. -/
theorem graph_pair : graph pair = {(none,some 0)} := by
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi,rfl⟩ := graph_entry hz
    fin_cases i
    · exact mem_singleton_self _
    · contradiction
  intro hz
  rw [mem_singleton.mp hz]
  exact ordinary_edge (x := zetaReal 7) rfl

/-- For n greater than one, coprimality automatically removes b = 0.
The independent delay on the ordinary coordinate has no effect. -/
theorem opening_eq {X : ℝ} (hx : 1 < X) (D : Set ℕ) :
    openingCosts X D = costs pair X {e | e 1 ∈ D} maxCost := by
  ext u
  constructor
  · rintro ⟨n,h₁,h₂,e,he,b,a,hb,ha,rfl⟩
    have hn : 1 < n := by exact_mod_cast hx.trans_le h₁
    have hb' : b ≠ 0 := by
      rintro rfl
      simp at hb
      omega
    refine ⟨n,h₁,h₂,![0,e],he,![b,a],?_,?_,?_⟩
    · intro i
      fin_cases i
      · exact hb'
      · exact ha
    · simpa [graph_pair,coprimeOn] using hb.symm
    rw [max_pair]
    rfl
  rintro ⟨n,h₁,h₂,e,he,a,ha,hc,rfl⟩
  refine ⟨n,h₁,h₂,e 1,he,a 0,a 1,?_,ha 1,?_⟩
  · apply Nat.Coprime.symm
    simpa [graph_pair,coprimeOn] using hc
  rw [max_pair]
  rfl

/-- The sharp exponent 1/2 in the opening display holds both at
the initial start and with all later starts available. -/
theorem Selected.opening (h : Selected 2 pair) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ D : Set ℕ, 0 ∈ D →
      X^(-(1/2:ℝ)-ε) ≤ sInf (openingCosts X D) ∧
        sInf (openingCosts X D) ≤ X^(-(1/2:ℝ)+ε) := by
  filter_upwards [h.estimates ε he,eventually_gt_atTop (1:ℝ)] with X hs hx
  intro D hD
  rw [opening_eq hx]
  simpa only [Nat.cast_ofNat] using (hs.1 {e | e 1 ∈ D} hD).2

end Examples

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
