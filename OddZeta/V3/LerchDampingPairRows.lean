module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingPairs
public import OddZeta.V3.LerchDampingFilterSymbol
public import Mathlib.Data.PNat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Conjugate-pair symbol ranks for the actual phase filters · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical

open Symbols

variable {P V J O : Type} [AddCommGroup V] [Module ℂ V] {v : ℂ → V}

/-- Arithmetic data for one base at a common denominator for all its shifts. -/
structure Base (v : ℂ → V) where
  /-- Chosen denominator. -/
  N : ℕ+
  /-- Damping base. -/
  β : ℂ
  /-- Inverse radical. -/
  t : ℂ
  /-- The prescribed power. -/
  root : t ^ (N : ℕ) = β⁻¹
  /-- Nonzero and nontorsion. -/
  radical : Radical t
  /-- Algebraicity of the radical. -/
  algebraic : t ∈ algebraicClosure ℚ ℂ
  /-- The coefficient subspace of fixed units. -/
  U : Submodule ℂ V
  /-- A finite field degree. -/
  degree : ℕ
  /-- Positivity of that degree. -/
  degree_pos : 0 < degree
  /-- A common lower bound for conjugate moduli. -/
  lower : ℝ
  /-- Orbit, place and rotation data before and after compression. -/
  levels : Levels degree N lower t v U

namespace Pairs

variable (D : Pairs P V) (B : P → Bool → Base v)
variable (key : J → P) (side : J → Bool) (h : J → ℕ) (μ η : J → ℂ)

/-- Exact finite filter data. Distinct shifts may be repeated only when
the phase or base differs. -/
structure Selection : Prop where
  /-- The two steps are the base brackets. -/
  step : ∀ p b, v (B p b).β = D.step p b
  /-- Both conjugate directions belong to the local unit subspace. -/
  units : ∀ p b c, D.step p c ∈ (B p b).U
  /-- Positive numerator. -/
  positive : ∀ j, 0 < h j
  /-- Last numerator equal to the denominator is allowed. -/
  upper : ∀ j, h j ≤ ((B (key j) (side j)).N : ℕ)
  /-- Every phase is a root of unity. -/
  torsion : ∀ j, ∃ m : ℕ, 0 < m ∧ μ j ^ m = 1
  /-- Each lift lies in the exact fiber. -/
  lift : ∀ j, η j ^ ((B (key j) (side j)).N : ℕ) = μ j
  /-- No repeated row within one base. -/
  distinct : ∀ p b, Function.Injective
    (fun j : Fiber key side p b => (h j.val, μ j.val))

/-- The exact first class of each selected shifted phase. -/
def selected (j : J) : V :=
  row (B (key j) (side j)).N (h j) (η j) (B (key j) (side j)).t v

variable {D B key side h μ η}

/-- The arithmetic level theorem supplies all the complementary ranks required
by the conjugate-pair symbol test. -/
theorem selection_ranks [Fintype J] (hv : IsBracket v)
    (H : D.Selection B key side h μ η) :
    D.Ranks key side (selected B key side h η) (fun p b => (B p b).U) := by
  refine ⟨H.units, ?_⟩
  intro p b
  let S := Fiber key side p b
  have hu (j : S) : h j.val ≤ ((B p b).N : ℕ) := by
    simpa only [j.property.1, j.property.2] using H.upper j.val
  have he (j : S) : η j.val ^ ((B p b).N : ℕ) = μ j.val := by
    simpa only [j.property.1, j.property.2] using H.lift j.val
  have hr := row_rank (B p b).degree_pos hv (B p b).radical (B p b).algebraic (B p b).levels
    (fun j : S => h j.val) (fun j : S => μ j.val) (fun j : S => η j.val)
    (fun j => H.positive j.val) hu (H.distinct p b) (fun j => H.torsion j.val) he
  have hy (j : S) : selected B key side h η j.val =
      row (B p b).N (h j.val) (η j.val) (B p b).t v := by
    simp only [selected, j.property.1, j.property.2]
  simpa only [hy] using hr

/-- The selected symbol, evaluated before simplifying the common step. -/
def tested (B : P → Bool → Base v) (key : J → P) (side : J → Bool) (h : J → ℕ)
    (η : J → ℂ) {r : ℕ} (j : J) (T : Test V ℂ r) : ℂ :=
  filteredSymbol (B (key j) (side j)).N (h j) (η j) (B (key j) (side j)).t v T

/-- Exact relation between a filtered symbol and its selected first class. -/
theorem tested_eq (hv : IsBracket v) (H : D.Selection B key side h μ η)
    {r : ℕ} (j : J) (T : Test V ℂ r) :
    tested B key side h η j T = (-1 : ℂ) ^ (r + 2) * ((B (key j) (side j)).t ^ h j)⁻¹ *
      symbol (selected B key side h η j) (D.step (key j) (side j)) T := by
  obtain ⟨m, hm, ht⟩ := H.torsion j
  let A := B (key j) (side j)
  have he : η j ^ ((A.N : ℕ) * m) = 1 := by rw [pow_mul, H.lift j, ht]
  rw [tested, filtered_symbol hv A.algebraic A.radical.1 A.root (Nat.mul_pos A.N.pos hm)
    he, H.step]
  rfl

/-- Full rank of the filtered rows relative to every finite list of radial
symbols, also relative to circle symbols as soon as r > 0. -/
theorem tested_free [Fintype J] [Fintype O] (hv : IsBracket v)
    (H : D.Selection B key side h μ η) (r : ℕ) (oldY oldZ : O → V)
    (ho : ∀ o, D.oldStep r (oldZ o)) :
    FreeMod (fun j (T : Test V ℂ (r + 1)) => tested B key side h η j T)
      (fun o T => symbol (oldY o) (oldZ o) T) := by
  have hf := D.free key side (selected B key side h η) (fun p b => (B p b).U)
    (selection_ranks hv H) (fun _ => 1) (fun _ => one_ne_zero) r oldY oldZ ho
  simp only [one_smul] at hf
  simp only [tested_eq hv H]
  exact free_scale hf _ (fun j => filter_scale_ne _ _ (B (key j) (side j)).radical.1)

end Pairs


end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
