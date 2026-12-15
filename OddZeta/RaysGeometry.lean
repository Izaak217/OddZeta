module

import Batteries.Tactic.Lint
public import OddZeta.RaysGenerators
public import OddZeta.RaysPacking
public import OddZeta.RaysVolume
public import OddZeta.RaysDivisible
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysGeometry · v0.3.1

The covering scale provides a complete geometric certificate for the finite-type sieve.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Filter Finset Curve Topology


open Asym Real


open Witness
variable {ι : Type} [Fintype ι] {X D L : ℕ} {P : ι → ℕ}
  {u : ℕ → ι → ℝ} {h α β : ι → ℝ}
  {A : Directions ι → Option ι → ℤ}

/-- Coordinatewise formulas for the original target volume. -/
theorem affine_volume (X D : ℕ) (P : ι → ℕ) (β h : ι → ℝ) :
    (∏ l : Option ι, (upper X β h l - lower X β h l) / l.elim D P) =
      Witness.volume X D P h := by
  rw [Fintype.prod_option]
  simp only [upper,lower,Option.elim_some,Option.elim_none,volume]
  rw [show 2*(X:ℝ)-X = X by ring]
  congr 1
  apply prod_congr rfl
  intro i _
  ring

/-- Replacing the formal radii by the actual width convention costs no factor. -/
theorem box_volume (X D : ℕ) (P : ι → ℕ) (h : ι → ℝ) :
    boxVolume D P (widths X h) = Witness.volume X D P h := rfl

variable [DecidableEq ι]

/-- The full geometry of the actual divisibility rows. The phase bound
only costs one covering radius and all boundary decisions remain strict. -/
theorem Covers.geometry
    (hc : Covers α D P L (widths X h))
    (hs : Steps A α (fun l => l.elim D P) L (widths X h))
    (hg : Generates A (fun l => l.elim D P))
    (hx : 2*Fintype.card (Directions ι) + 1 ≤ X)
    (hL : 8 ≤ L) (hL' : L ≤ X)
    (hd : ∀ l : Option ι, 0 < l.elim D P)
    (hh : ∀ i, 0 < h i ∧ h i ≤ 1/2)
    (hα : ∀ i, 2*|α i| + |β i| + 1 ≤ X)
    (he : ∀ n : ℕ, X ≤ n → ∀ i, |u n i - (α i*n + β i)| ≤ h i/L)
    (G : Finset (Option ι × Option ι)) :
    LatticeBounds G (divisibleRows u X D P h) A (fun l => l.elim D P)
      L (GraphSieve.budget ((X:ℝ)^2)) (faceCost ι (packCost ι) * Witness.volume X D P h) ∧
    |((divisibleRows u X D P h).card:ℝ) - Witness.volume X D P h| ≤
      volumeCost ι * Witness.volume X D P h / L := by
  have hw := divisible_window (D:=D) (P:=P) (fun i => (hh i).2) he
  have hL₀ : 0 < L := by omega
  have hx₀ : 2 ≤ (X:ℝ) := by exact_mod_cast (show 2 ≤ X by omega)
  have hr (l : Option ι) : 0 < widths X h l := by
    cases l with
    | none => exact Nat.cast_pos.mpr (hL₀.trans_le hL')
    | some i => exact (hh i).1
  have hlen (l : Option ι) : widths X h l ≤ upper X β h l - lower X β h l := by
    cases l with
    | none => simp only [widths,upper,lower,Option.elim_none]; linarith
    | some i => simp only [widths,upper,lower,Option.elim_some]; linarith only [(hh i).1]
  constructor
  · refine hw.lattice hs hL₀ hr (packCost_pos ι) (hc.packing hL₀ hr hd)
      hg hx hL' (hs.row_size hx₀ hL₀ hh hα) ?_ G
    intro z hz
    obtain ⟨hl,hr',_⟩ := (mem_divisibleRows (fun i => (hh i).2)).mp hz
    exact hw.row_size hx₀ hL₀ hh hα hz (abs_le.mpr ⟨by linarith,hr'.le⟩)
  · have hcard := hc.volume hL hr hd hw hlen (divisible_fill (fun i => (hh i).2) he)
    rw [affine_volume] at hcard
    exact hcard

end OddZeta.GraphSieve
end

#lint+ docBlameThm
