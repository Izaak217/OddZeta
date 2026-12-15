module

import Batteries.Tactic.Lint
public import OddZeta.PhaseBisectWindow
public import OddZeta.PhaseBisectPolynomial
public import OddZeta.PhaseBisectConvergents
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseBisectSearch · v0.3.1

Executable compressed enumeration, with an exact equivalence for every order and integer.
-/

@[expose] public section

section
namespace OddZeta.Search.Phase.Bisect

open Finset

/-- A line label and the half-open range of progression parameters to report. -/
abbrev Piece := ℤ × Segment

/-- A denominator, a numerator and a list of compressed answer ranges. -/
structure Answer where
  /-- Modulus used to decode the order. -/
  q : ℕ
  /-- Slope numerator used to decode the order and the nearest integer. -/
  a : ℤ
  /-- Each tile covers all parameters in a nonempty half-open interval. -/
  tiles : List Piece
  deriving Repr

/-- A pair is present when one of the reported ranges decodes to that pair. -/
def Answer.Covers (o : Answer) (n : ℕ) (m : ℤ) : Prop :=
  ∃ z ∈ o.tiles, ∃ t, Inside z.2 t ∧ index o.q o.a z.1 t = n ∧ point o.q o.a z.1 t = m

namespace Signal

/-- Solve the exact sign inequality for one label in the chosen dyadic window. -/
def sections (f : Signal) (X q : ℕ) (a j : ℤ) : List Segment :=
  solve 9 (f.score q a j) (after X q a j) (after (2*X) q a j)

/-- Assemble the compressed answer for a supplied rational approximant. -/
def pieces (f : Signal) (X q : ℕ) (a : ℤ) : Answer :=
  ⟨q,a,(f.labels q).flatMap fun j => (f.sections X q a j).map fun s => (j,s)⟩

/-- Obtain the approximant by continued fractions and return the compressed answer. -/
def fast (f : Signal) (X : ℕ) : Answer :=
  let qa := approximate X f.α
  f.pieces X qa.1 qa.2

variable {f : Signal} {X q n : ℕ} {a m : ℤ}

/-- The exact inequality on one progression, in the original arithmetic variables. -/
theorem sections_spec (f : Signal) (hq : 0 < q) (hu : q ≤ X)
    (hc : Nat.Coprime a.natAbs q) (j : ℤ) (t : ℕ) :
    (∃ s ∈ f.sections X q a j, Inside s t) ↔
      X < index q a j t ∧ index q a j t ≤ 2*X ∧
        f.passes (index q a j t) (point q a j t) := by
  rw [sections,solve_spec (f.score_degree q a j),← and_assoc,window_iff hq hu,and_assoc]
  exact and_congr_right fun h => and_congr_right fun _ =>
    f.score_iff hq hc j t ((hq.trans_le hu).trans h)

/-- Equivalence for any valid externally supplied approximant. -/
theorem pieces_spec (hq : 0 < q) (hu : q ≤ X) (hc : Nat.Coprime a.natAbs q)
    (ha : |q*f.α-a| ≤ 1/(X:ℚ)) :
    (f.pieces X q a).Covers n m ↔ X < n ∧ n ≤ 2*X ∧ f.passes n m := by
  simp only [Answer.Covers,pieces]
  constructor
  · rintro ⟨z,hz,t,ht,h₁,h₂⟩
    obtain ⟨j,_,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hz
    subst n m
    exact (f.sections_spec hq hu hc j t).mp ⟨s,hs,ht⟩
  · rintro ⟨hl,hr,h⟩
    let j := (q:ℤ)*m-a*n
    have hj : j ∈ f.labels q := in_labels hq hu ha hl hr h
    obtain ⟨t,ht,hm⟩ := on_line (j:=j) hq hc (n:=n) (m:=m) rfl
    obtain ⟨s,hs,hs'⟩ := (f.sections_spec hq hu hc j t).mpr
      (by rw [ht,hm];exact ⟨hl,hr,h⟩)
    exact ⟨(j,s),List.mem_flatMap.mpr ⟨j,hj,List.mem_map.mpr ⟨s,hs,rfl⟩⟩,t,hs',ht,hm⟩

/-- Unconditional correctness for every rational coefficient tuple and positive X. -/
theorem fast_spec (f : Signal) (hX : 0 < X) (n : ℕ) (m : ℤ) :
    (f.fast X).Covers n m ↔ X < n ∧ n ≤ 2*X ∧ f.passes n m := by
  obtain ⟨hq,hu,hc,ha⟩ := approximate_spec hX f.α
  exact pieces_spec hq hu hc ha

end Signal

end OddZeta.Search.Phase.Bisect
end

#lint+ docBlameThm
