module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterReset
public import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

/-! # Alternating face maps under adjacent collapses · v3.0.0

The two components above one original face are consecutive. Reset sends
them to the same label. The alternating differential is computed on
ordered lists. On cochains vanishing on degeneracies the two conflicting
terms cancel, even after any prefix is inserted. The same calculation
applies degreewise to coefficient diagrams with commuting restrictions.
-/

@[expose] public section

namespace OddZeta.V3.Character.Cube.Suspension.Faces

variable {I J V : Type} [AddCommGroup V]

/-- Alternately delete one entry of an ordered list. -/
def diff (f : List I → V) : List I → V
  | [] => 0
  | i :: l => f l - diff (fun t => f (i :: t)) l

/-- The deletion rule in positive length. -/
theorem cons (f : List I → V) (i : I) (l : List I) :
    diff f (i :: l) = f l - diff (fun t => f (i :: t)) l := by rw [diff]

/-- The zero cochain has zero differential. -/
theorem zero (l : List I) : diff (fun _ => (0 : V)) l = 0 := by
  induction l with
  | nil => rw [diff]
  | cons i l ih => rw [cons, ih, sub_zero]

/-- Deletion is additive. -/
theorem sub (f g : List I → V) (l : List I) :
    diff (fun t => f t - g t) l = diff f l - diff g l := by
  induction l generalizing f g with
  | nil => simp [diff]
  | cons i l ih =>
    rw [cons, cons, cons, ih (fun t => f (i::t)) (fun t => g (i::t))]
    abel

/-- The two orders of deleting distinct labels have opposite sign. -/
theorem square (f : List I → V) (l : List I) : diff (diff f) l = 0 := by
  induction l generalizing f with
  | nil => rw [diff]
  | cons i l ih =>
    have he : (fun t => diff f (i::t)) =
        (fun t => f t - diff (fun u => f (i::u)) t) := funext (cons f i)
    rw [cons, he, sub, ih, sub_zero, sub_self]

/-- Normalized cochains vanish on two adjacent identical entries. -/
def Normal (f : List I → V) : Prop := ∀ l i r, f (l ++ i :: i :: r) = 0

/-- Prefixing a fixed label preserves normalization. -/
theorem Normal.prefix {f : List I → V} (hf : Normal f) (i : I) :
    Normal (fun t => f (i::t)) := fun l j r => hf (i::l) j r

/-- The two conflicting deletions cancel and all other terms are degenerate. -/
theorem Normal.closed {f : List I → V} (hf : Normal f) : Normal (diff f) := by
  intro l i r
  induction l generalizing f with
  | nil =>
    have he : (fun t => f (i::i::t)) = fun _ => (0 : V) := funext (hf [] i)
    rw [List.nil_append, cons, cons, he, zero, sub_zero, sub_self]
  | cons j l ih =>
    rw [List.cons_append, cons, hf, ih (hf.prefix j), sub_zero]

/-- Label pullback including all degenerate tuples. -/
def pull (g : I → J) (f : List J → V) (l : List I) : V := f (l.map g)

/-- Pullback of a normalized cochain remains normalized. -/
theorem Normal.pull {f : List J → V} (hf : Normal f) (g : I → J) :
    Normal (Faces.pull g f) := by
  intro l i r
  simp only [Faces.pull, List.map_append, List.map_cons]
  exact hf _ _ _

/-- Pullback commutes with the alternating differential. -/
theorem natural (g : I → J) (f : List J → V) (l : List I) :
    diff (pull g f) l = pull g (diff f) l := by
  induction l generalizing f with
  | nil => simp [diff, pull]
  | cons i l ih =>
    simp only [pull, List.map_cons, cons]
    exact congrArg (fun x => f (l.map g) - x) (ih (fun t => f (g i :: t)))

variable [DecidableEq I]

/-- Consecutive labels for the two components over each original face. -/
def ordered (l : List I) : List (I × Bool) :=
  l.flatMap fun i => [(i, false), (i, true)]

/-- The two components above a reset face both land on its second component. -/
def collapse (i : I) (b : I × Bool) := if b.1 = i then (i, true) else b

/-- Both the pullback and its differential vanish on a repeated target label. -/
theorem cancellation (i : I) (l r : List (I × Bool)) {f : List (I × Bool) → V}
    (hf : Normal f) :
    pull (collapse i) f (l ++ (i,false)::(i,true)::r) = 0 ∧
    diff (pull (collapse i) f) (l ++ (i,false)::(i,true)::r) = 0 := by
  rw [natural]
  simp only [pull, List.map_append, List.map_cons,
    show collapse i (i,false) = (i,true) from ite_eq_left rfl,
    show collapse i (i,true) = (i,true) from ite_eq_left rfl]
  exact ⟨hf _ _ _, hf.closed _ _ _⟩

/-- On the ordered list the two conflicting labels occur adjacently. -/
theorem ordered_cancellation (i : I) (l r : List I) {f : List (I × Bool) → V}
    (hf : Normal f) :
    pull (collapse i) f (ordered (l ++ i::r)) = 0 ∧
    diff (pull (collapse i) f) (ordered (l ++ i::r)) = 0 := by
  have he : ordered (l ++ i::r) = ordered l ++ (i,false)::(i,true)::ordered r := by
    simp [ordered]
  rw [he]
  exact cancellation _ _ _ hf

end OddZeta.V3.Character.Cube.Suspension.Faces

#lint+ docBlameThm
