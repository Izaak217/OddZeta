module

import Batteries.Tactic.Lint
public import OddZeta.RaysSeventh
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysOpeningReal · v0.3.1

The opening minimum for every sufficiently large real block and every allowed delay subset.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Asym.Ray

open Filter Finset Curve Topology


open Witness Kernel PrimeLogs FreeStarts Real

variable {T : RowTheory Gamma ℚ_[2]}

/-- The dimension-two error scale on a real block. -/
theorem radius {X : ℝ} (hX : 0 < X) (a : ℝ) :
    (localMass 1 (fun _ : Fin 2 => 1) / X)^(1/(Fintype.card (Fin 2):ℝ)) * X^a =
    X^(-1/2+a) := by
  simp only [localMass, Nat.cast_one, prod_const_one, mul_one, Fintype.card_fin,
    Nat.cast_ofNat,one_div,Real.inv_rpow hX.le,← Real.rpow_neg hX.le,← Real.rpow_add hX]
  congr 1
  ring

/-- Costs with coprime ordinary numerator and denominator and nonzero
polynomial correction. The admissible delays are any set containing zero. -/
def unrestricted (X : ℝ) (I : Set ℕ) : Set ℝ :=
  {z | ∃ n : ℕ, X ≤ n ∧ (n:ℝ) < 2*X ∧ ∃ e ∈ I, ∃ b a : ℤ,
    n.Coprime b.natAbs ∧ a ≠ 0 ∧ z = max |(n:ℝ)*zetaReal 7 - b| |gridPhase 4 e n - a|}

/-- The opening assertion on arbitrary sufficiently late real blocks. -/
theorem opening_real (C : CoordinateSubspace) (E : IntegralExtension.Input T)
    (test : T.DualTest) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ I : Set ℕ, 0 ∈ I →
      X^(-1/2-ε) ≤ sInf (unrestricted X I) ∧
      sInf (unrestricted X I) ≤ X^(-1/2+ε) := by
  have h := (seventh_weighted C E test ∅ opening_simple one_pos hε).1
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with X hx hX
  have hp := zero_lt_one.trans hX
  obtain ⟨hl,n,m,hnl,hnu,_,hc,_,_,he⟩ := hx 1 (by simp [sPart]) (fun _ => 1)
    (by simp [sPart]) (opening_units 1).1 (by simp [localMass])
  intro I hI
  rw [sub_eq_add_neg,← radius hp,← radius hp]
  refine sandwich ?_ ?_ (max_le (he 0).2.2.2.2.1 (he 1).2.2.2.2.1)
  · rintro z ⟨j,hj,hk,e,_,b,a,hb,ha,rfl⟩
    have hb' : b ≠ 0 := by
      intro hz
      subst b
      simp at hb
      subst j
      simp at hj
      linarith
    obtain ⟨i,hi⟩ := (hl j hj hk ![0,e] ![b,a]
      (by intro i; fin_cases i; exact hb'; exact ha) (by simp [sPart]) (by simp [sPart])).2
    fin_cases i
    · exact hi.le.trans (le_max_left _ _)
    · exact hi.le.trans (le_max_right _ _)
  · exact ⟨n,hnl,hnu,0,hI,m 0,m 1,opening_coprime.mp hc,(he 1).2.1,rfl⟩

/-- Every true block is included in the rounded block. This direction is
used only to prove finiteness of the list of small values. -/
theorem unrestricted_subset (X : ℝ) (I : Set ℕ) :
    unrestricted X I ⊆ openingCosts ⌈X⌉₊ I := by
  rintro z ⟨n,h₁,h₂,e,he,b,a,hb,ha,rfl⟩
  have h : (n:ℝ) < 2*(⌈X⌉₊:ℝ) := h₂.trans_le
    (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num))
  exact ⟨n,mem_Ico.mpr ⟨Nat.ceil_le.mpr h₁,by exact_mod_cast h⟩,e,he,b,a,hb,ha,rfl⟩

/-- The infimum is a minimum even on a real block with infinitely many starts. -/
theorem opening_real_attained (C : CoordinateSubspace) (E : IntegralExtension.Input T)
    (test : T.DualTest) :
    ∀ᶠ X : ℝ in atTop, ∀ I : Set ℕ, 0 ∈ I →
      sInf (unrestricted X I) ∈ unrestricted X I := by
  classical
  have hu := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [opening_real C E test (by norm_num : (0:ℝ) < 1/4),
    ceil_top.eventually shortList_complete,
    hu.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),eventually_gt_atTop (1:ℝ)]
      with X hx hshort hsmall hX
  intro I hI
  have hn : (unrestricted X I).Nonempty :=
    ⟨_,⌈X⌉₊,Nat.le_ceil _,by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hX.le)],
      0,hI,1,1,by simp,one_ne_zero,rfl⟩
  have hl : sInf (unrestricted X I) < 1/2 := by
    apply (hx I hI).2.trans_lt
    rw [show (-1:ℝ)/2+1/4 = -(1/4) by norm_num]
    exact hsmall
  have ha : ∃ z ∈ unrestricted X I, z < 1/2 := by
    by_contra! h
    exact hl.not_ge (le_csInf hn h)
  obtain ⟨z,hz,hz'⟩ := ha
  let U := (shortList ⌈X⌉₊).filter (fun t => t ∈ unrestricted X I)
  have hm : z ∈ U := mem_filter.mpr ⟨hshort _ _ (unrestricted_subset X I hz) hz',hz⟩
  obtain ⟨u,hu',hmin⟩ := U.exists_min_image id ⟨z,hm⟩
  have hm' : u ∈ unrestricted X I := (mem_filter.mp hu').2
  have hle : ∀ t ∈ unrestricted X I, u ≤ t := by
    intro t ht
    rcases lt_or_ge t (1/2) with ht' | ht'
    · exact hmin t (mem_filter.mpr ⟨hshort I _ (unrestricted_subset X I ht) ht',ht⟩)
    · exact (show u ≤ z from hmin z hm).trans (hz'.le.trans ht')
  rw [le_antisymm (csInf_le ⟨u,fun _ => hle _⟩ hm') (le_csInf ⟨u,hm'⟩ hle)]
  exact hm'

end OddZeta.Asym.Ray
end

#lint+ docBlameThm
