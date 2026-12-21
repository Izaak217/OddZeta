module

import Batteries.Tactic.Lint
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose
import Mathlib.Tactic.SplitIfs

/-! # Pairings for paths and moving elliptic poles · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Period


variable {K I : Type} [Field K]

/-- Weil pairing in a chosen symplectic basis, in additive coordinates. -/
def area (x y : K × K) : K := x.1 * y.2 - x.2 * y.1

/-- For a column indexed by a path, the other index specifies a puncture pair. -/
def cross (x y : I → K × K) (i j : I) : K := area (x j) (y i)

/-- The difference between the two orders of composition. -/
def shift (x y : I → K × K) (i j : I) : K := cross x y i j - cross y x i j

/-- The two alternating signs, from the commutator and the pairing, cancel. -/
theorem shift_symm (x y : I → K × K) (i j : I) :
    shift x y i j = shift x y j i := by
  simp only [shift, cross, area]
  ring

/-- An affine action on the lifted paths with a fixed absolute curve.
The central increment depends on the initial absolute coordinates. -/
def liftPath (x : I → K × K) (z : I → I → K)
    (s : (I → K × K) × (I → I → K)) : (I → K × K) × (I → I → K) :=
  (x + s.1, z + s.2 + cross x s.1)

/-- Multiplication law for two lifts, with arbitrary central parts. -/
theorem lift_comp (x y : I → K × K) (z w : I → I → K)
    (s : (I → K × K) × (I → I → K)) :
    liftPath x z (liftPath y w s) = liftPath (x + y) (z + w + cross x y) s := by
  apply Prod.ext
  · simp [liftPath, add_assoc]
  · funext i j
    simp [liftPath, cross, area]
    ring

/-- Reversing two lifts changes only the central coordinate. -/
theorem lift_swap (x y : I → K × K) (z w : I → I → K)
    (s : (I → K × K) × (I → I → K)) :
    liftPath x z (liftPath y w s) = liftPath 0 (shift x y) (liftPath y w (liftPath x z s)) := by
  rw [lift_comp, lift_comp y x]
  apply Prod.ext
  · simp [liftPath, add_comm x y]
  · funext i j
    simp [liftPath, shift, cross, area]
    ring

variable [LinearOrder I]

/-- Exactly one coordinate per unordered pair, including the diagonal. -/
abbrev Triangle (I : Type) [LinearOrder I] := {x : I × I // x.1 ≤ x.2}

/-- Restrict commutator entries to the retained positions. -/
def sector (x y : I → K × K) (a : Triangle I) : K :=
  shift x y a.val.1 a.val.2

/-- Off the diagonal one ordered pair contributes, and on it both do. -/
theorem axis_shift (a b : Triangle I) (c : K) :
    sector (fun i => if i = a.val.2 then (c, (0 : K)) else 0)
      (fun i => if i = a.val.1 then ((0 : K), 1) else 0) b =
    if b = a then (if a.val.1 = a.val.2 then 2*c else c) else 0 := by
  rcases a with ⟨⟨i,j⟩, hij⟩
  rcases b with ⟨⟨u,v⟩, huv⟩
  simp only [sector, shift, cross, area, Subtype.mk.injEq, Prod.mk.injEq]
  by_cases h : u = i ∧ v = j
  · rcases h with ⟨rfl,rfl⟩
    by_cases e : u = v
    · subst v
      simp [two_mul]
    · simp [e, Ne.symm e]
  · have hh : ¬ (u = j ∧ v = i) := by
      rintro ⟨rfl, rfl⟩
      exact h ⟨le_antisymm huv hij, le_antisymm hij huv⟩
    rw [ite_eq_right h]
    split_ifs <;> simp_all

variable [CharZero K]

/-- A single bracket suffices to displace exactly one selected position. -/
theorem single_shift (a : Triangle I) (c : K) :
    ∃ x y : I → K × K, ∀ b, sector x y b = if b = a then c else 0 := by
  let d := if a.val.1 = a.val.2 then c/2 else c
  refine ⟨fun i => if i = a.val.2 then (d, 0) else 0,
    fun i => if i = a.val.1 then (0, 1) else 0, fun b => ?_⟩
  rw [axis_shift]
  have hc : (2 : K) * (c / 2) = c := by ring
  by_cases he : a.val.1 = a.val.2
  · simp [he, d, hc]
  · simp [he, d]

/-- The diagonal-normalized brackets fill the whole triangular centre. -/
theorem all_shifts [Fintype I] (w : Triangle I → K) :
    ∃ x y : Triangle I → I → K × K,
      ∀ b : Triangle I, (∑ a : Triangle I, sector (x a) (y a) b) = w b := by
  classical
  choose x y h using fun a => single_shift a (w a)
  refine ⟨x, y, fun b => ?_⟩
  rw [Finset.sum_eq_single b]
  · exact (h b b).trans (by simp)
  · intro a _ ha
    exact (h a b).trans (by simp [Ne.symm ha])
  · simp

end OddZeta.V3.Period

#lint+ docBlameThm
