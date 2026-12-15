module

import Batteries.Tactic.Lint
public import OddZeta.RaysDirections
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysGenerators · v0.3.1

Geometric data at the finite-type length without logarithmic loss.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Filter Finset Curve Topology


open Asym Real


variable {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → ℝ} {a : ℝ}

/-- The same finite-type inequality yields all required short shifts
and a uniform covering estimate for arbitrary translates of small boxes. -/
theorem FiniteType.generators (hf : FiniteType α a) (ha : 0 ≤ a) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {W L D : ℕ} {P : ι → ℕ} {X u : ℝ} {h : ι → ℝ},
      0 < W → 0 < L → D ∣ W → (∀ i, P i ∣ W) → 0 < X → 0 < u → u ≤ 1 →
      (∀ i, u ≤ h i) → C*((W:ℝ)*L)^(a+1) ≤ X*u^a →
      Covers α D P L (widths X h) ∧
      ∃ A : Directions ι → Option ι → ℤ,
        Steps A α (fun l => l.elim D P) L (widths X h) ∧
        Generates A (fun l => l.elim D P) := by
  obtain ⟨B,hB,hb⟩ := hf.cover ha
  have hr := room_pos ι
  have hR : (1:ℝ) ≤ room ι := Nat.one_le_cast.mpr hr
  refine ⟨B*(2*(room ι:ℝ))^(a+1),one_le_mul_of_one_le_of_one_le hB
    (one_le_rpow (by linarith) (by positivity)),?_⟩
  intro W L D P X u h hW hL hd hp hx hu hu' hh hc
  have ht : Covers α (2*D) (fun i => 2*P i) (room ι*L) (widths X h) := by
    apply hb (W:=2*W) (by positivity) (by positivity) (Nat.mul_dvd_mul_left _ hd)
      (fun i => Nat.mul_dvd_mul_left _ (hp i)) hu hu' hh
    push_cast
    rw [show 2*(W:ℝ)*(room ι * (L:ℝ)) = (2*(room ι:ℝ))*(W*L) by ring,
      mul_rpow (by positivity) (by positivity),← mul_assoc]
    exact hc
  have hw (l : Option ι) : 0 < widths X h l := by
    cases l with
    | none => exact hx
    | some i => exact hu.trans_le (hh i)
  exact ⟨ht.relax hL hw,ht.directions hL⟩

end OddZeta.GraphSieve
end

#lint+ docBlameThm
