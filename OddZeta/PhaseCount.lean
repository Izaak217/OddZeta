module

import Batteries.Tactic.Lint
public import OddZeta.PhaseCountCut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseCount · v0.3.1

The logarithmic count over all orders and offsets in Appendix A.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Finset Filter Real

/-- A uniform four-order bound at each offset in each sufficiently
large power window implies a logarithmic total for every finite list.
The initial orders and both endpoints of each power window are included. -/
theorem count_power_windows {P : ℕ → ℕ → Prop}
    (h : ∃ M : ℕ, 0 < M ∧ ∀ᶠ Z : ℝ in atTop, ∀ e : ℕ, ∀ f : Fin 5 → ℕ,
      (∀ i, Z^M ≤ (f i:ℝ) ∧ (f i:ℝ) ≤ Z^(M+1) ∧ P (f i) e) → ¬ Function.Injective f)
    (he : ∀ n e, P n e → e ≤ Search.E n) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, 2 ≤ Y → ∀ S : Finset (ℕ × ℕ),
      (∀ x ∈ S, x.1 ≤ Y ∧ P x.1 x.2) → (S.card:ℝ) ≤ C*Real.log Y := by
  obtain ⟨M,hM,hs⟩ := h
  obtain ⟨T,hT⟩ := eventually_atTop.mp hs
  let L := max T 2
  let N := ⌈L^(M+1)⌉₊
  let B := ((N+1)*(Search.E N+1):ℕ)
  let C := ((B:ℝ)+12*((M:ℝ)+1))/Real.log 2
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hC : 0 < C := by unfold C; positivity
  have hcost : C*Real.log 2 = (B:ℝ)+12*((M:ℝ)+1) := div_mul_cancel₀ _ h₂.ne'
  have hb : 12*((M:ℝ)+1) ≤ C*Real.log 2 := by
    rw [hcost]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  refine ⟨C,hC,?_⟩
  intro Y
  induction Y using Nat.strong_induction_on with
  | ind Y ih =>
    intro hY S hS
    by_cases hsmall : Y ≤ N
    · have hu : S.card ≤ B := PowerWindows.initial he (fun x hx =>
        ⟨(hS x hx).1.trans hsmall,(hS x hx).2⟩)
      have ht : (B:ℝ) ≤ C*Real.log 2 := by rw [hcost]; exact le_add_of_nonneg_right (by positivity)
      exact (Nat.cast_le.mpr hu).trans (ht.trans (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by norm_num) (by exact_mod_cast hY)) hC.le))
    have hy : L^(M+1) ≤ (Y:ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_of_not_ge hsmall))
    obtain ⟨Z,hz,hy',ht,ht'⟩ := PowerWindows.choose_root hM (le_max_right _ _ : 2 ≤ L) hy
    have hz₂ := (le_max_right T 2).trans hz
    have hsp : PowerWindows.Sparse P M Z := hT Z ((le_max_left _ _).trans hz)
    refine PowerWindows.concatenate hC hz₂ hy' ht ?_ ?_
    · apply PowerWindows.block_log hsp he hY hz₂ hy' hb
      intro x hx
      obtain ⟨hx',hl⟩ := mem_filter.mp hx
      exact ⟨hl,hS x hx'⟩
    · apply ih _ ht' ht
      intro x hx
      obtain ⟨hx',hl⟩ := mem_filter.mp hx
      exact ⟨Nat.le_floor (le_of_not_ge hl),(hS x hx').2⟩

end OddZeta.Search.Phase
end

#lint+ docBlameThm
