module

import Batteries.Tactic.Lint
public import OddZeta.PhaseBisectSearch
public import Mathlib.Data.List.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseBisectLocal · v0.3.1

Locality of all binary searches and of the recursive polynomial partition.
-/

@[expose] public section

section
namespace OddZeta.Search.Phase.Bisect

open Finset

/-- Bisection depends only on the Boolean answers in the input interval.
This includes the observed number of midpoint tests. -/
theorem seek_congr {p r : ℕ → Bool} {lo hi : ℕ} (d : ℕ)
    (h : ∀ i, lo ≤ i → i < hi → p i = r i) :
    seek p d lo hi = seek r d lo hi := by
  induction d generalizing lo hi with
  | zero => rfl
  | succ d ih =>
    rw [seek,seek]
    by_cases hl : lo < hi
    · simp only [ite_eq_left hl,h ((lo+hi)/2) (by omega) (by omega)]
      split
      · rw [ih (lo:=lo) (hi:=(lo+hi)/2) (fun i h₁ h₂ => h i h₁ (by omega))]
      · rw [ih (lo:=(lo+hi)/2+1) (hi:=hi) (fun i h₁ h₂ => h i (by omega) h₂)]
    · simp only [ite_eq_right hl]

variable {d q : ℕ} {f g : ℕ → ℚ} {s : Segment}

/-- Splitting depends only on the parent interval and at most one extra
position for the first difference. -/
theorem halve_congr (h : ∀ i, i ≤ s.2+1 → f i = g i) :
    halve f q s = halve g q s := by
  have he : seek (test f s) q s.1 s.2 = seek (test g s) q s.1 s.2 := by
    apply seek_congr
    intro i hl hr
    apply Bool.eq_iff_iff.mpr
    rw [test,test,decide_eq_true_eq,decide_eq_true_eq,delta,delta,h i (by omega),
      h (s.1+1) (by omega),h s.1 (by omega)]
  simp only [halve,pivot,he]

/-- Iterating the first difference d times extends the required interval by
at most d positions. The second callback need not be a polynomial. -/
theorem parts_congr (hf : Degree d f) (hs : s.1 ≤ s.2) (hq : s.2-s.1 < 2^q)
    (h : ∀ i, i ≤ s.2+d → f i = g i) : parts d f s q = parts d g s q := by
  induction d generalizing f g with
  | zero => rfl
  | succ d ih =>
    have hp := partition hf.lower hs hq
    have hd : ∀ i, i ≤ s.2+d → delta f i = delta g i := by
      intro i hi
      rw [delta,delta,h i (by omega),h (i+1) (by omega)]
    rw [parts,parts,← ih hf.lower hd]
    apply List.flatMap_congr
    intro t ht
    have hu := (hp.inside t ht).2.2
    exact halve_congr fun i hi => h i (by omega)

/-- The sign list is unchanged by any modification outside the bounded
range used by finite differences and the final filter. -/
theorem solve_congr (hf : Degree d f) (lo hi : ℕ)
    (h : ∀ i, i ≤ max lo hi+d → f i = g i) : solve d f lo hi = solve d g lo hi := by
  have hu := fuel_bound lo hi
  let s := (lo,max lo hi)
  have hl : s.1 ≤ s.2 := le_max_left _ _
  have hr : s.2-s.1 < 2^fuel lo hi := by dsimp [s];omega
  have hp := partition hf hl hr
  rw [solve,solve,← parts_congr hf hl hr h]
  apply List.filter_congr
  intro t ht
  obtain ⟨_,h₁,h₂⟩ := hp.inside t ht
  have hu' : t.1 ≤ max lo hi := h₁.trans h₂
  simp only [h t.1 (by omega)]

/-- The progression search is determined by scores through position 2X+10.
In particular all required primitive scores are covered by the height estimate. -/
theorem Signal.sections_congr (f : Signal) (X q : ℕ) (a j : ℤ) (g : ℕ → ℚ)
    (h : ∀ i, i ≤ 2*X+10 → f.score q a j i = g i) :
    f.sections X q a j = solve 9 g (after X q a j) (after (2*X) q a j) := by
  have hb (Y : ℕ) : after Y q a j ≤ Y+1 :=
    Nat.succ_le_succ ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  apply solve_congr (f.score_degree q a j)
  intro i hi
  have h₁ := hb X
  have h₂ := hb (2*X)
  exact h i (by omega)

end OddZeta.Search.Phase.Bisect
end

#lint+ docBlameThm
