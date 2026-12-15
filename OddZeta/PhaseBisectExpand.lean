module

import Batteries.Tactic.Lint
public import OddZeta.PhaseBisectSearch
public import OddZeta.PhaseBisectOrdered
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseBisectExpand · v0.3.1

Output-sensitive decoding of all reported pairs, with no repetitions.
-/

@[expose] public section

section
namespace OddZeta.Search.Phase.Bisect

open Finset

/-- Decode a label and a natural parameter to the corresponding order and integer. -/
def decode (q : ℕ) (a j : ℤ) (t : ℕ) : ℕ × ℤ := (index q a j t,point q a j t)

/-- Expand just the reported answer ranges. There is no scan of other orders. -/
def Answer.expand (o : Answer) : List (ℕ × ℤ) :=
  o.tiles.flatMap fun z => (members z.2).map (decode o.q o.a z.1)

/-- The decoded list denotes exactly the compressed answer. -/
theorem Answer.mem_expand (o : Answer) (n : ℕ) (m : ℤ) :
    (n,m) ∈ o.expand ↔ o.Covers n m := by
  simp only [expand,Covers,List.mem_flatMap,List.mem_map,mem_members,decode,Prod.mk.injEq]

namespace Signal

variable {f : Signal} {X q n : ℕ} {a m : ℤ}

/-- Each label is searched at most once. -/
theorem labels_nodup (f : Signal) (q : ℕ) : (f.labels q).Nodup := by
  refine List.nodup_range.map ?_
  intro i j h
  exact_mod_cast (add_left_cancel h : (i:ℤ) = j)

/-- Decoding a single label after aggregating the accepted parameters. -/
def answers (f : Signal) (X q : ℕ) (a j : ℤ) : List (ℕ × ℤ) :=
  ((f.sections X q a j).flatMap members).map (decode q a j)

/-- Grouping the decoded pairs by label preserves the actual list order. -/
theorem pieces_expand (f : Signal) (X q : ℕ) (a : ℤ) :
    (f.pieces X q a).expand = (f.labels q).flatMap (f.answers X q a) := by
  have he : f.answers X q a = fun j =>
      (f.sections X q a j).flatMap (fun s => (members s).map (decode q a j)) := by
    funext j
    exact List.map_flatMap (l:=f.sections X q a j) (g:=members) (f:=decode q a j)
  simp only [Answer.expand,pieces,he,List.flatMap_assoc,List.flatMap_map]

/-- No progression produces a duplicate answer. -/
theorem answers_nodup (f : Signal) (X : ℕ) (hq : 0 < q) (a j : ℤ) :
    (f.answers X q a j).Nodup := by
  have h : Ordered (f.sections X q a j) := solve_ordered (f.score_degree q a j) _ _
  exact h.nodup.map (fun _ _ he => index_injective hq a j (congrArg Prod.fst he))

/-- A decoded pair determines the integer label uniquely. -/
theorem answers_label (hq : 0 < q) (hc : Nat.Coprime a.natAbs q)
    {j : ℤ} {p : ℕ × ℤ} (hp : p ∈ f.answers X q a j) :
    (q:ℤ)*p.2-a*p.1 = j := by
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hp
  exact label_index hq hc j t

/-- No two labels emit the same answer, and no answer is repeated within a label. -/
theorem pieces_nodup (f : Signal) (X : ℕ) (hq : 0 < q) (hc : Nat.Coprime a.natAbs q) :
    (f.pieces X q a).expand.Nodup := by
  rw [pieces_expand,List.nodup_flatMap]
  refine ⟨fun j _ => f.answers_nodup X hq a j, List.Pairwise.imp ?_ (f.labels_nodup q)⟩
  intro j k h p hp hp'
  exact h ((answers_label hq hc hp).symm.trans (answers_label hq hc hp'))

/-- The output-sensitive list version of the full rational search. -/
def enumerate (f : Signal) (X : ℕ) : List (ℕ × ℤ) := (f.fast X).expand

/-- Specification of the final list, for all rational phases and positive X. -/
theorem enumerate_spec (f : Signal) (hX : 0 < X) (n : ℕ) (m : ℤ) :
    (n,m) ∈ f.enumerate X ↔ X < n ∧ n ≤ 2*X ∧ f.passes n m :=
  ((f.fast X).mem_expand n m).trans (f.fast_spec hX n m)

/-- Each exact solution appears only once. -/
theorem enumerate_nodup (f : Signal) (hX : 0 < X) :
    (f.enumerate X).Nodup := by
  obtain ⟨hq,_,hc,_⟩ := approximate_spec hX f.α
  exact f.pieces_nodup X hq hc

end Signal

end OddZeta.Search.Phase.Bisect
end

#lint+ docBlameThm
