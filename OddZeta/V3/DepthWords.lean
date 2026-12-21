module

import Batteries.Tactic.Lint
public import OddZeta.V3.DepthBracket

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! # Leading words in arbitrary truncated representations · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Binary


variable {A : Type} [Ring A]

/-- Binary lexicographic code within a fixed length. -/
def code : List Letter → ℕ
  | [] => 0
  | b :: w => (if b then 2 ^ w.length else 0) + code w

/-- Comparison of homogeneous words. -/
def Before (u v : List Letter) : Prop := u.length = v.length ∧ code u < code v

/-- Concatenation gives this mixed-radix identity, including initial zeros. -/
theorem code_append (u v : List Letter) :
    code (u ++ v) = code u * 2 ^ v.length + code v := by
  induction u with
  | nil => simp [code]
  | cons b w ih =>
    cases b <;> simp [code, ih, List.length_append, pow_add, add_mul, add_assoc]

variable {u v w : List Letter}

/-- Transitivity at a given length. -/
theorem Before.trans (h : Before u v) (he : Before v w) : Before u w :=
  ⟨h.1.trans he.1, h.2.trans he.2⟩

/-- Prefixes preserve the code order within one length. -/
theorem Before.prepend (h : Before u v) (w : List Letter) : Before (w++u) (w++v) := by
  simp only [Before, List.length_append, code_append, h.1, h.2, add_lt_add_iff_left, and_self]

/-- Suffixes preserve the code order within one length. -/
theorem Before.suffix (h : Before u v) (w : List Letter) : Before (u++w) (v++w) := by
  refine ⟨by simp [h.1], ?_⟩
  rw [code_append, code_append]
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right h.2 (by positivity)) _

/-- Ordered product of shifts in the traversal convention. -/
def word (F Z : A) (u : List Letter) : A :=
  (u.map (fun b => if b then Z else F)).prod

/-- Concatenation becomes composition on columns, with the rightmost shift first. -/
theorem word_append (F Z : A) (s t : List Letter) :
    word F Z (s++t) = word F Z s * word F Z t := by
  simp [word]

/-- Signed sums of words strictly above the designated word. Coefficients
of integral Lie polynomials need only addition and subtraction. -/
inductive Tail (F Z : A) (u : List Letter) : A → Prop
  | zero : Tail F Z u 0
  | higher (v : List Letter) (h : Before u v) : Tail F Z u (word F Z v)
  | plus {x y} (a : Tail F Z u x) (b : Tail F Z u y) : Tail F Z u (x+y)
  | minus {x y} (a : Tail F Z u x) (b : Tail F Z u y) : Tail F Z u (x-y)

variable {F Z X Y : A}

/-- Enlarge the allowed tail by lowering its initial word. -/
theorem Tail.lower (h : Tail F Z v X) (e : Before u v) : Tail F Z u X := by
  induction h with
  | zero => exact .zero
  | higher w hw => exact .higher _ (e.trans hw)
  | plus _ _ a b => exact a.plus b
  | minus _ _ a b => exact a.minus b

/-- Multiplication by a single word on the left. -/
theorem Tail.left (h : Tail F Z v X) (u : List Letter) : Tail F Z (u++v) (word F Z u * X) := by
  induction h with
  | zero => rw [mul_zero]; exact .zero
  | higher w hw => rw [← word_append]; exact .higher _ (hw.prepend u)
  | plus _ _ a b => rw [mul_add]; exact a.plus b
  | minus _ _ a b => rw [mul_sub]; exact a.minus b

/-- Multiplication by a single word on the right. -/
theorem Tail.right (h : Tail F Z u X) (v : List Letter) : Tail F Z (u++v) (X * word F Z v) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero
  | higher w hw => rw [← word_append]; exact .higher _ (hw.suffix v)
  | plus _ _ a b => rw [add_mul]; exact a.plus b
  | minus _ _ a b => rw [sub_mul]; exact a.minus b

/-- Multiplying two strict tails stays above the concatenation. -/
theorem Tail.both (h : Tail F Z u X) (k : Tail F Z v Y) : Tail F Z (u++v) (X*Y) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero
  | higher w hw => exact (k.left w).lower (hw.suffix v)
  | plus _ _ a b => rw [add_mul]; exact a.plus b
  | minus _ _ a b => rw [sub_mul]; exact a.minus b

/-- The designated monomial has coefficient one before all the others. -/
def Monic (F Z : A) (u : List Letter) (X : A) : Prop := Tail F Z u (X - word F Z u)

/-- Multiplicativity of a prescribed leading word. -/
theorem Monic.mul (h : Monic F Z u X) (k : Monic F Z v Y) : Monic F Z (u++v) (X*Y) := by
  unfold Monic at *
  have he := ((h.right v).plus (k.left u)).plus (h.both k)
  rw [word_append]
  convert he using 1
  simp only [sub_mul, mul_sub]
  abel

/-- A bracket with the Lyndon cut has the unreversed leading word. -/
theorem Monic.bracket (h : Monic F Z u X) (k : Monic F Z v Y)
    (e : Before (u++v) (v++u)) : Monic F Z (u++v) (X*Y-Y*X) := by
  have hv : Tail F Z (u++v) (Y*X) := by
    have hh : Tail F Z (v++u) (Y*X - word F Z (v++u)) := k.mul h
    simpa using (hh.lower e).plus (.higher _ e)
  unfold Monic
  rw [sub_right_comm]
  exact Tail.minus (h.mul k) hv

/-- Only the local Lyndon inequalities at the internal nodes enter the proof. -/
def Tree.ordered : Tree → Prop
  | .pair => True
  | .pre t => t.ordered ∧ Before ([.F] ++ t.read) (t.read ++ [.F])
  | .post t => t.ordered ∧ Before (t.read ++ [.Z]) ([.Z] ++ t.read)
  | .join s t => s.ordered ∧ t.ordered ∧ Before (s.read ++ t.read) (t.read ++ s.read)

/-- Triangularity of the standard tree operator in any associative ring. -/
theorem Tree.monic (t : Tree) (ht : t.ordered) (F Z : A) :
    Monic F Z t.read (t.act F Z (F*Z-Z*F)) := by
  have hf : Monic F Z [.F] F := by simp [Monic, word, Letter.F]; exact .zero
  have hz : Monic F Z [.Z] Z := by simp [Monic, word, Letter.Z]; exact .zero
  induction t with
  | pair => exact hf.bracket hz (by constructor <;> decide)
  | pre t ih => exact hf.bracket (ih ht.1) ht.2
  | post t ih => exact (ih ht.1).bracket hz ht.2
  | join s t a b => exact (a ht.1).bracket (b ht.2.1) ht.2.2

end OddZeta.V3.Binary

#lint+ docBlameThm
