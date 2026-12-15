module

import Batteries.Tactic.Lint
public import OddZeta.RaysOpening
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysMinimum · v0.3.1

Attainment of the opening minimum with unrestricted delays.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Ray

open Filter Finset Curve Topology


open Witness Kernel PrimeLogs FreeStarts Real

variable {T : RowTheory Gamma ℚ_[2]}

/-- At distance strictly below one half, the correction is forced by rounding. -/
theorem forced {x : ℝ} {b : ℤ} (h : |x-b| < 1/2) : round x = b := by
  rw [round_eq_iff,Set.mem_Ico]
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  constructor <;> linarith

/-- Finite list containing all attainable costs below one half at large
indices, even with infinitely many starts. -/
def shortList (X : ℕ) : Finset ℝ :=
  (Ico X (2*X)).biUnion fun n => (range (cutoff 1 n)).image fun e =>
    max |(n:ℝ)*zetaReal 7 - round ((n:ℝ)*zetaReal 7)|
      |gridPhase 4 e n - round (gridPhase 4 e n)|

/-- Monotonicity and the exact logarithmic cutoff apply to the diagonal
grid as well. The nonzero polynomial correction is essential. -/
theorem shortList_complete :
    ∀ᶠ X : ℕ in atTop, ∀ I : Set ℕ, ∀ z ∈ openingCosts X I, z < 1/2 → z ∈ shortList X := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (cutoff_small (A:=1) one_pos (by decide : 0 < 4))
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop (0:ℕ)] with X hX hX'
  rintro I z ⟨n,hn,e,_,b,a,_,ha,rfl⟩ hz
  obtain ⟨hb',ha'⟩ := max_lt_iff.mp hz
  have hn' := (mem_Ico.mp hn).1
  have hp := hX'.trans_le hn'
  have hv : 1/2 < |gridPhase 4 e n| := by
    have ht := abs_sub_le (a:ℝ) (gridPhase 4 e n) 0
    rw [sub_zero,sub_zero,abs_sub_comm] at ht
    linarith [one_le_abs_cast ha]
  have he : e < cutoff 1 n := by
    rw [← ray_one 4 n e,abs_of_pos (ray_pos one_pos hp 4 e)] at hv
    exact lt_of_not_ge fun h => (hN n (hX.trans hn')).not_ge
      (hv.le.trans (ray_antitone one_pos hp 4 h))
  exact mem_biUnion.mpr ⟨n,hn,mem_image.mpr
    ⟨e,mem_range.mpr he,by rw [forced hb',forced ha']⟩⟩

/-- A cost is available in every nonempty positive block at delay zero. -/
theorem opening_nonempty {X : ℕ} (hX : 0 < X) {I : Set ℕ} (hI : 0 ∈ I) :
    (openingCosts X I).Nonempty :=
  ⟨_,X,mem_Ico.mpr ⟨le_rfl,by omega⟩,0,hI,1,1,by simp,one_ne_zero,rfl⟩

/-- The opening infimum is attained. This remains true when only an
arbitrary subset of the delays containing zero is permitted. -/
theorem opening_attained (C : CoordinateSubspace) (E : IntegralExtension.Input T)
    (test : T.DualTest) :
    ∀ᶠ X : ℕ in atTop, ∀ I : Set ℕ, 0 ∈ I →
      sInf (openingCosts X I) ∈ openingCosts X I := by
  classical
  have hu := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [opening C E test (by norm_num : (0:ℝ) < 1/4),shortList_complete,
    hu.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),eventually_gt_atTop (0:ℕ)]
    with X hx hshort hsmall hX
  intro I hI
  have hl : sInf (openingCosts X I) < 1/2 := by
    apply (hx I hI).2.trans_lt
    rw [show (-1:ℝ)/2+1/4 = -(1/4) by norm_num]
    exact hsmall
  have ha : ∃ z ∈ openingCosts X I, z < 1/2 := by
    by_contra! h
    exact hl.not_ge (le_csInf (opening_nonempty hX hI) h)
  obtain ⟨z,hz,hz'⟩ := ha
  let U := (shortList X).filter (fun t => t ∈ openingCosts X I)
  have hm : z ∈ U := mem_filter.mpr ⟨hshort _ _ hz hz',hz⟩
  obtain ⟨u,hu',hmin⟩ := U.exists_min_image id ⟨z,hm⟩
  have hm' : u ∈ openingCosts X I := (mem_filter.mp hu').2
  have hle : ∀ t ∈ openingCosts X I, u ≤ t := by
    intro t ht
    rcases lt_or_ge t (1/2) with ht' | ht'
    · exact hmin t (mem_filter.mpr ⟨hshort I _ ht ht',ht⟩)
    · exact (show u ≤ z from hmin z hm).trans (hz'.le.trans ht')
  rw [le_antisymm (csInf_le ⟨u,fun _ => hle _⟩ hm') (le_csInf ⟨u,hm'⟩ hle)]
  exact hm'

end OddZeta.Asym.Ray
end

#lint+ docBlameThm
