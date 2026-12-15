module

import Batteries.Tactic.Lint
public import OddZeta.RaysControl
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysTyped · v0.3.1

A uniform geometric bound for all scale-admissible integer blocks.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Filter Finset Curve Topology


open Asym Real


open Witness

variable {ι : Type} [Fintype ι] [DecidableEq ι] {α β : ι → ℝ} {u : ℕ → ι → ℝ}
  {a : ℝ}

/-- The finite-type and inverse-linear hypotheses yield all geometric
data simultaneously. The constants do not depend on the widths, divisors,
prime sets, or the admissible integer length. -/
theorem FiniteType.geometry (hf : FiniteType α a) (ha : 1 ≤ a)
    (hu : ∀ i, Err 1 (fun n => u n i - (α i*n + β i)))
    (G : Finset (Option ι × Option ι)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℕ in atTop,
      ∀ {D W L : ℕ} {P : ι → ℕ} {t : ℝ} {h : ι → ℝ},
      0 < W → 8 ≤ L → D ∣ W → (∀ i, P i ∣ W) → 0 < t → t ≤ 1 →
      (∀ i, t ≤ h i ∧ h i ≤ 1/2) → C*((W:ℝ)*L)^(a+1) ≤ X*t^a →
      L ≤ X ∧ 1 ≤ 2*packCost ι * volume X D P h / L ∧
      |((divisibleRows u X D P h).card:ℝ) - volume X D P h| ≤
        volumeCost ι * volume X D P h / L ∧
      ∃ A : Directions ι → Option ι → ℤ,
        (∀ j (l : Option ι), (↑(l.elim D P):ℤ) ∣ A j l) ∧
        LatticeBounds G (divisibleRows u X D P h) A (fun l => l.elim D P)
          L (GraphSieve.budget ((X:ℝ)^2)) (faceCost ι (packCost ι) * volume X D P h) := by
  obtain ⟨B,hB,hb⟩ := affine_uniform hu
  obtain ⟨E,hE,hgen⟩ := hf.generators (zero_le_one.trans ha)
  let C := max B E
  have hC : 1 ≤ C := hB.trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  have hα : ∀ᶠ X : ℕ in atTop, ∀ i, 2*|α i| + |β i| + 1 ≤ X :=
    eventually_all.mpr fun _ => tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hb,hα,eventually_ge_atTop (2*Fintype.card (Directions ι)+1)]
    with X hu' hα' hx
  intro D W L P t h hW hL hd hp ht ht' hh hc
  have hL₀ : 0 < L := by omega
  obtain ⟨hl,hb'⟩ := covering_budget ha hC hW hL₀ ht ht' hc
  have hx' : (0:ℝ) < X := Nat.cast_pos.mpr (hL₀.trans_le hl)
  have hd' (l : Option ι) : 0 < l.elim D P := by
    cases l with
    | none => exact Nat.pos_of_dvd_of_pos hd hW
    | some i => exact Nat.pos_of_dvd_of_pos (hp i) hW
  have hh' (i) := And.intro (ht.trans_le (hh i).1) (hh i).2
  have hr (l : Option ι) : 0 < widths X h l := by
    cases l with
    | none => exact hx'
    | some i => exact (hh' i).1
  have he (n : ℕ) (hn : X ≤ n) (i : ι) :
      |u n i - (α i*n + β i)| ≤ h i/L := by
    refine (hu' n hn i).trans ((div_le_div_of_nonneg_right
      (show B ≤ C from le_max_left _ _) hx'.le).trans ?_)
    rw [div_le_div_iff₀ hx' (by positivity),mul_comm (h i)]
    exact hb'.trans (mul_le_mul_of_nonneg_left (hh i).1 hx'.le)
  obtain ⟨hcov,A,hA,hspan⟩ := hgen hW hL₀ hd hp hx' ht ht' (fun i => (hh i).1)
    ((mul_le_mul_of_nonneg_right (show E ≤ C from le_max_right _ _) (by positivity)).trans hc)
  obtain ⟨hlat,hvol⟩ := hcov.geometry hA hspan hx hL hl hd' hh' hα' he G
  exact ⟨hl,hcov.volume_floor hL₀ hr hd',hvol,A,hA.1,hlat⟩

end OddZeta.GraphSieve
end

#lint+ docBlameThm
