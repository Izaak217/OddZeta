module

import Batteries.Tactic.Lint
public import OddZeta.SearchRealList
public import OddZeta.SearchFastList
public import OddZeta.PhaseCountBlocks
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.SearchAllDen · v0.3.1

Dyadic combination of the denominator blocks in Appendix A.
-/

@[expose] public section

section
namespace OddZeta.Search

open Finset Filter
open scoped Topology


/-- Only large blocks need the modular form. The small fallback is finite. -/
def bandSearch (X : ℕ) : Finset (ℕ × ℕ) :=
  if 7 ≤ X then listMod X else denominatorList X

/-- The modular substitution preserves every list element. -/
theorem bandSearch_eq (X : ℕ) : bandSearch X = denominatorList X := by
  unfold bandSearch
  split
  · exact listMod_eq (by assumption)
  · rfl

/-- Combine the logarithmically many blocks meeting the search range. -/
def allDen (Y : ℕ) : Finset (ℕ × ℕ) :=
  ((range (E Y + 1)).biUnion fun j => (bandSearch (2^j)).filter
    fun z => 2^j ≤ z.1 ∧ z.1 < 2*2^j).filter fun z => z.1 ≤ Y

/-- A uniform output bound by the number of dyadic levels. -/
theorem allDen_budget : ∃ K : ℕ, ∀ Y, (allDen Y).card ≤ (E Y + 1)*K := by
  obtain ⟨K,hK⟩ := denominator_bound
  refine ⟨K,fun Y => ?_⟩
  unfold allDen
  refine (card_filter_le _ _).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _j ∈ range (E Y + 1), K := by
      apply sum_le_sum
      intro j hj
      rw [bandSearch_eq]
      exact (card_filter_le _ _).trans (hK _)
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]

/-- The count is logarithmic uniformly in the terminal order. -/
theorem allDen_card :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, 2 ≤ Y → ((allDen Y).card:ℝ) ≤ C*Real.log Y := by
  obtain ⟨K,hK⟩ := allDen_budget
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨3*((K:ℝ)+1)/Real.log 2,by positivity,?_⟩
  intro Y hy
  have h := Phase.PowerWindows.offset_log hy
  have ha : ((allDen Y).card:ℝ) ≤ ((E Y:ℝ)+1)*((K:ℝ)+1) := by
    have hh := Nat.cast_le (α:=ℝ) |>.mpr (hK Y)
    push_cast at hh
    exact hh.trans (by gcongr; linarith)
  refine ha.trans ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ hl]
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ K+1)]

/-- Membership is exact for all sufficiently large orders independently of Y. -/
theorem allDen_spec :
    ∀ᶠ n : ℕ in atTop, ∀ Y N, (n,N) ∈ allDen Y ↔
      n ≤ Y ∧ n ≤ N ∧ N < 3*n ∧ (qmin n N:ℚ) ≤ limit n N := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 denominator_spec
  filter_upwards [eventually_ge_atTop (2*L),eventually_gt_atTop (0:ℕ)] with n h hn
  intro Y N
  simp only [allDen,mem_filter,mem_biUnion,mem_range,bandSearch_eq]
  constructor
  · rintro ⟨⟨j,_,hm,_,hr⟩,hy⟩
    have hb : L ≤ 2^j := by omega
    exact ⟨hy,((hL _ hb n N).mp hm).2.2⟩
  · rintro ⟨hy,hl,hu,hq⟩
    let j := Nat.log 2 n
    have ha : 2^j ≤ n := Nat.pow_log_le_self 2 hn.ne'
    have hb : n < 2*2^j := by
      rw [←pow_succ']
      exact Nat.lt_pow_succ_log_self (by decide) n
    have hle : j < E Y + 1 := by
      by_contra! h'
      have hw := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) h'
      rw [pow_succ'] at hw
      have hh : Y ≤ 2^E Y := Nat.le_pow_clog (by decide) _
      omega
    have ht : L ≤ 2^j := by omega
    exact ⟨⟨j,hle,(hL _ ht n N).mpr ⟨ha,hb,hl,hu,hq⟩,ha,hb⟩,hy⟩

/-- Restriction to any large order costs a uniformly bounded number of starts. -/
theorem allDen_slice : ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ Y,
    ((allDen Y).filter (fun z => z.1 = n)).card ≤ K := by
  obtain ⟨K,hK⟩ := denominator_bound
  refine ⟨K,?_⟩
  filter_upwards [allDen_spec,denominator_spec,eventually_gt_atTop (0:ℕ)] with n hn hs hp
  intro Y
  refine (card_le_card ?_).trans (hK n)
  rintro ⟨m,N⟩ hm
  obtain ⟨hm,he⟩ := mem_filter.mp hm
  change m = n at he
  subst m
  exact (hs _ _).mpr ⟨le_rfl,by omega,((hn _ _).mp hm).2⟩

end OddZeta.Search
end

#lint+ docBlameThm
