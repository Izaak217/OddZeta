module

import Batteries.Tactic.Lint
public import OddZeta.PhaseBisectSolve
public import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseBisectOrdered · v0.3.1

Disjointness of all reported segments, including the endpoints of repeated cuts.
-/

@[expose] public section

section
namespace OddZeta.Search.Phase.Bisect

open Finset

/-- The end of a segment is no greater than the beginning of the next segment. -/
def Ordered (L : List Segment) : Prop := L.Pairwise fun s t => s.2 ≤ t.1

/-- Every level of the partition is ordered, so no point can be emitted twice. -/
theorem parts_ordered {d q : ℕ} {f : ℕ → ℚ} {s : Segment} (h : Degree d f)
    (hs : s.1 ≤ s.2) (hq : s.2-s.1 < 2^q) : Ordered (parts d f s q) := by
  induction d generalizing f with
  | zero => simp [parts,Ordered]
  | succ d ih =>
    have hp := partition h.lower hs hq
    have hv t (ht : t ∈ parts d (delta f) s q) :
        Cut (test f t) t.1 t.2 (pivot f q t) := by
      obtain ⟨hl,hr,hu⟩ := hp.inside t ht
      exact pivot_correct (hp.uniform t ht) hr (by omega)
    rw [parts,Ordered,List.pairwise_flatMap]
    constructor
    · intro t _
      simp [halve]
    · refine List.Pairwise.imp_of_mem ?_ (ih h.lower)
      intro t u ht hu htu x hx y hy
      exact (child_bounds (hv t ht) hx).2.2.trans
        (htu.trans (child_bounds (hv u hu) hy).1)

/-- Filtering to the reported subintervals preserves the order and disjointness. -/
theorem solve_ordered {d : ℕ} {f : ℕ → ℚ} (h : Degree d f) (lo hi : ℕ) :
    Ordered (solve d f lo hi) := by
  have hu := fuel_bound lo hi
  have ho := parts_ordered h (s:=(lo,max lo hi)) (q:=fuel lo hi)
    (le_max_left _ _) (by dsimp;omega)
  exact List.Pairwise.filter _ ho

/-- The complete ascending list of parameters in one reported segment. -/
def members (s : Segment) : List ℕ := (List.range (s.2-s.1)).map (fun i => s.1+i)

/-- The finite list agrees exactly with the half-open interval convention. -/
theorem mem_members {s : Segment} {t : ℕ} : t ∈ members s ↔ Inside s t := by
  rw [members,List.mem_map,Inside]
  simp only [List.mem_range]
  constructor
  · rintro ⟨i,hi,he⟩
    omega
  · rintro ⟨hl,hr⟩
    exact ⟨t-s.1,by omega,by omega⟩

/-- An ordered list of ranges expands without repetitions. -/
theorem Ordered.nodup {L : List Segment} (h : Ordered L) :
    (L.flatMap members).Nodup := by
  rw [List.nodup_flatMap]
  constructor
  · intro s _
    exact List.nodup_range.map (fun _ _ h => Nat.add_left_cancel h)
  · refine List.Pairwise.imp ?_ h
    intro x y hxy i hx hy
    exact ((mem_members.mp hx).2.trans_le (hxy.trans (mem_members.mp hy).1)).false

end OddZeta.Search.Phase.Bisect
end

#lint+ docBlameThm
