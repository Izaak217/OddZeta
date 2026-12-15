module

import Batteries.Tactic.Lint
public import OddZeta.PhaseBisectSplit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseBisectParts · v0.3.1

Recursive partition into intervals of constant sign.
-/

@[expose] public section

section
namespace OddZeta.Search.Phase.Bisect

open Finset

/-- Recursive partition by successive forward differences, using the
same depth budget on every subinterval. -/
def parts (d : ℕ) (f : ℕ → ℚ) (s : Segment) (q : ℕ) : List Segment :=
  match d with
  | 0 => [s]
  | j+1 => (parts j (delta f) s q).flatMap (halve f q)

/-- The degree bound is stated through the vanishing of forward differences. -/
def Degree (d : ℕ) (f : ℕ → ℚ) : Prop := delta^[d+1] f = 0

/-- A full certificate for a sign partition on a given parent. -/
structure Partition (s : Segment) (f : ℕ → ℚ) (L : List Segment) : Prop where
  /-- All child endpoints are inside the parent, with empty intervals allowed. -/
  inside : ∀ t ∈ L, s.1 ≤ t.1 ∧ t.1 ≤ t.2 ∧ t.2 ≤ s.2
  /-- The list covers exactly the parent. -/
  cover : ∀ i, (∃ t ∈ L, Inside t i) ↔ Inside s i
  /-- Each child has a uniform nonpositivity decision. -/
  uniform : ∀ t ∈ L, Homogeneous f t

variable {s : Segment} {f : ℕ → ℚ} {d q : ℕ} {L : List Segment}

/-- A zero first difference makes a sequence constant everywhere. -/
theorem Degree.constant (h : Degree 0 f) (i : ℕ) : f i = f 0 := by
  change delta f = 0 at h
  induction i with
  | zero => rfl
  | succ i ih => exact (sub_eq_zero.mp (congrFun h i)).trans ih

/-- Passing to the first difference reduces the certified degree. -/
theorem Degree.lower (h : Degree (d+1) f) : Degree d (delta f) := by
  unfold Degree at *
  rw [Function.iterate_succ_apply] at h
  exact h

/-- One level of bisections turns a difference partition into a sign partition. -/
theorem Partition.refine (h : Partition s (delta f) L) (hq : s.2-s.1 < 2^q) :
    Partition s f (L.flatMap (halve f q)) := by
  have hp t (ht : t ∈ L) : Cut (test f t) t.1 t.2 (pivot f q t) := by
    obtain ⟨hl,hr,hu⟩ := h.inside t ht
    exact pivot_correct (h.uniform t ht) hr (by omega)
  constructor
  · intro u hu
    obtain ⟨t,ht,ht'⟩ := List.mem_flatMap.mp hu
    obtain ⟨hl,_,hr⟩ := h.inside t ht
    obtain ⟨h₁,h₂,h₃⟩ := child_bounds (hp t ht) ht'
    exact ⟨hl.trans h₁,h₂,h₃.trans hr⟩
  · intro i
    rw [← h.cover i]
    constructor
    · rintro ⟨u,hu,hi⟩
      obtain ⟨t,ht,ht'⟩ := List.mem_flatMap.mp hu
      exact ⟨t,ht,(child_cover (hp t ht) i).mp ⟨u,ht',hi⟩⟩
    · rintro ⟨t,ht,hi⟩
      obtain ⟨u,hu,hu'⟩ := (child_cover (hp t ht) i).mpr hi
      exact ⟨u,List.mem_flatMap.mpr ⟨t,ht,hu⟩,hu'⟩
  · intro u hu
    obtain ⟨t,ht,ht'⟩ := List.mem_flatMap.mp hu
    exact child_sign (hp t ht) ht'

/-- All recursive levels are justified by one top-level difference bound. -/
theorem partition (h : Degree d f) (hs : s.1 ≤ s.2) (hq : s.2-s.1 < 2^q) :
    Partition s f (parts d f s q) := by
  induction d generalizing f with
  | zero =>
    rw [parts]
    refine ⟨?_,?_,?_⟩
    · intro t ht
      obtain rfl := List.mem_singleton.mp ht
      exact ⟨le_rfl,hs,le_rfl⟩
    · intro i
      simp
    · intro t _ i j _ _
      rw [h.constant i,h.constant j]
  | succ d ih =>
    rw [parts]
    exact (ih h.lower).refine hq

/-- Exact list length after one refinement. -/
theorem halve_length (f : ℕ → ℚ) (q : ℕ) (L : List Segment) :
    (L.flatMap (halve f q)).length = L.length*2 := by
  induction L with
  | nil => rfl
  | cons s L ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,ih]
    simp only [halve,List.length_cons,List.length_nil]
    omega

/-- The degree alone bounds the number of output pieces. -/
theorem parts_length (d : ℕ) (f : ℕ → ℚ) (s : Segment) (q : ℕ) :
    (parts d f s q).length = 2^d := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih => rw [parts,halve_length,ih,pow_succ]

end OddZeta.Search.Phase.Bisect
end

#lint+ docBlameThm
