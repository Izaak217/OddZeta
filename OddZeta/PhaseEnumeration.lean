module

import Batteries.Tactic.Lint
public import OddZeta.PhaseSparse
public import OddZeta.PhaseUnique
public import OddZeta.PhaseBisectBlock
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseEnumeration · v0.3.1

Dyadic implementation of the phase list with no iteration over all orders.
-/

@[expose] public section

section
namespace OddZeta.Search.Phase

open Finset Filter Asym
open scoped Topology


/-- On an open-left dyadic block the truncation order is constant. -/
theorem level {n j : ℕ} : E n = j+1 ↔ 2^j < n ∧ n ≤ 2*2^j := by
  have ha : j < E n ↔ 2^j < n := Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)
  have hb : E n ≤ j+1 ↔ n ≤ 2*2^j := by
    rw [E,Nat.clog_le_iff_le_pow (by decide : 1 < 2),pow_succ']
  rw [←ha,←hb]
  omega

/-- Generate pairs of orders and delays by rational bisection on one block. -/
def segment (j : ℕ) : Finset (ℕ × ℕ) :=
  ((Bisect.block (signal (j+1)) (j+1) (2^j)).toFinset).image
    fun t => (t.2.1,t.1)

/-- Exact membership includes both endpoint conventions and the squared test. -/
theorem segment_spec {j n e : ℕ} :
    (n,e) ∈ segment j ↔ E n = j+1 ∧ Pass n e := by
  constructor
  · intro h
    obtain ⟨⟨u,v,m⟩,hv,hp⟩ := mem_image.mp h
    change (v,u) = (n,e) at hp
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
    have ⟨he,hl,hr,hm⟩ :=
      (Bisect.block_spec _ (by positivity : 0 < 2^j) (j+1) u v m).mp (List.mem_toFinset.mp hv)
    have hn := level.mpr ⟨hl,hr⟩
    refine ⟨hn,?_⟩
    simp only [Pass,hn]
    exact ⟨he,m,hm⟩
  · rintro ⟨hn,he,m,hm⟩
    rw [hn] at he hm
    obtain ⟨hl,hr⟩ := level.mp hn
    exact mem_image.mpr ⟨(e,n,m),List.mem_toFinset.mpr
      ((Bisect.block_spec _ (by positivity) _ _ _ _).mpr ⟨he,hl,hr,hm⟩),rfl⟩

/-- Generate all phase candidates through a given order, starting at two. -/
def through (Y : ℕ) : Finset (ℕ × ℕ) :=
  ((range (E Y)).biUnion segment).filter (fun z => z.1 ≤ Y)

/-- Bisection yields exactly the retained set without false positives. -/
theorem through_spec {Y n e : ℕ} :
    (n,e) ∈ through Y ↔ 2 ≤ n ∧ n ≤ Y ∧ Pass n e := by
  rw [through,mem_filter,mem_biUnion]
  constructor
  · rintro ⟨⟨j,_,hj⟩,hy⟩
    obtain ⟨hl,hp⟩ := segment_spec.mp hj
    exact ⟨(Nat.one_le_pow _ _ (by decide : 0 < 2)).trans_lt (level.mp hl).1,hy,hp⟩
  · rintro ⟨hn,hy,hp⟩
    have hne : 0 < E n := Nat.clog_pos (by decide : 1 < 2) (by omega)
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hne.ne'
    have hle : E n ≤ E Y := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      (hy.trans (Nat.le_pow_clog (by decide) _))
    exact ⟨⟨j,mem_range.mpr (by omega),segment_spec.mpr ⟨hj,hp⟩⟩,hy⟩

/-- The output bound applies directly to the rational computation. -/
theorem through_card (h : LogTwoMeasure) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, 2 ≤ Y → ((through Y).card:ℝ) ≤ C*Real.log Y := by
  obtain ⟨C,hC,hc⟩ := total h
  exact ⟨C,hC,fun Y hy => hc Y hy _ fun x hx => (through_spec.mp hx).2⟩

/-- The intermediate output size on a dyadic block before discarding ordinates. -/
theorem segment_output (h : LogTwoMeasure) :
    ∀ᶠ j : ℕ in atTop, (Bisect.block (signal (j+1)) (j+1) (2^j)).length ≤ (j+2)*4 := by
  have ht : Tendsto (fun j : ℕ => 2^j : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually (Bisect.block_eventual_four (sparse h))] with j hj
  refine hj (j+1) (signal (j+1)) ?_
  intro e he n m hl hr hp
  have hf : E n = j+1 := level.mpr ⟨hl,hr⟩
  rw [Pass,hf]
  exact ⟨he,m,hp⟩

end OddZeta.Search.Phase
end

#lint+ docBlameThm
