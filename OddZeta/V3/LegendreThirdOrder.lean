module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreOrdinaryLower
public import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreThirdOrder · v3.0.0

An exact labelling of all ordinary paths and the upper triangle by
unordered pairs, retaining diagonal terms.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


open Forms Forms.Abel Beta

namespace Third

variable {I : Type} {J : I → Type}

/-- Any entry of the square on a specified curve. -/
abbrev Square (J : I → Type) := Σ i, J i × J i

/-- Unordered endpoint pairs on each curve, including diagonal pairs. -/
abbrev Pair (J : I → Type) := Σ i, Sym2 (J i)

/-- Forget the order of a third-kind slot. -/
def forget : Square J → Pair J
  | ⟨i,j,k⟩ => ⟨i,Sym2.mk j k⟩

/-- The upper-triangular orientation of an unordered pair. -/
def sort {D : Type} [LinearOrder D] : Sym2 D → {p : D × D // p.1 ≤ p.2} :=
  Sym2.lift ⟨fun j k => ⟨(min j k,max j k),le_trans (min_le_left ..) (le_max_left ..)⟩,
    fun j k => Subtype.ext (Prod.ext (min_comm j k) (max_comm j k))⟩

/-- The sorted orientation has the same unordered label. -/
theorem sorted {D : Type} [LinearOrder D] (p : Sym2 D) :
    Sym2.mk (sort p).val.1 (sort p).val.2 = p := by
  induction p using Sym2.ind with
  | _ j k =>
    change Sym2.mk (min j k) (max j k) = Sym2.mk j k
    rcases le_total j k with h|h
    · rw [min_eq_left h,max_eq_right h]
    rw [min_eq_right h,max_eq_left h,Sym2.eq_swap]

variable [∀ i, LinearOrder (J i)]

/-- Pick the canonical upper-triangular representatives. -/
def upper : Pair J → Square J
  | ⟨i,p⟩ => ⟨i,(sort p).val⟩

/-- Forgetting order after orientation gives the original pair. -/
theorem forget_upper (p : Pair J) : forget (upper p) = p := by
  obtain ⟨i,p⟩ := p
  exact congrArg (fun x : Sym2 (J i) => (⟨i,x⟩ : Pair J)) (sorted p)

/-- Each slot of the mixed geometric table is either an ordinary
slot or an unordered third-kind label. -/
def split (J : I → Type) [∀ i, LinearOrder (J i)] :
    Period.Label I (Slots J) ≃ (Ordinary J ⊕ Pair J) where
  toFun
    | .inl i => .inl (.inl i)
    | .inr (.inl i) => .inl (.inr (.inl i))
    | .inr (.inr (.inl i)) => .inl (.inr (.inr (.inl i)))
    | .inr (.inr (.inr ⟨i,j,.inl _⟩)) => .inl (.inr (.inr (.inr (.inl ⟨i,j⟩))))
    | .inr (.inr (.inr ⟨i,j,.inr (.inl _)⟩)) => .inl (.inr (.inr (.inr (.inr ⟨i,j⟩))))
    | .inr (.inr (.inr ⟨i,j,.inr (.inr k)⟩)) => .inr ⟨i,Sym2.mk j k.val⟩
  invFun
    | .inl a => Samples.ordinarySlot J a
    | .inr ⟨i,p⟩ => .inr (.inr (.inr ⟨i,(sort p).val.1,
        .inr (.inr ⟨(sort p).val.2,(sort p).property⟩)⟩))
  left_inv := by
    rintro (i|i|i|⟨i,j,_|_|k⟩) <;> try rfl
    have he : sort (Sym2.mk j k.val) = ⟨(j,k.val),k.property⟩ := by
      apply Subtype.ext
      exact Prod.ext (min_eq_left k.property) (max_eq_right k.property)
    dsimp only
    rw [he]
  right_inv := by
    rintro (a|⟨i,p⟩)
    · rcases a with i|i|i|⟨i,j⟩|⟨i,j⟩ <;> rfl
    exact congrArg Sum.inr (forget_upper (J := J) ⟨i,p⟩)

/-- A third-kind integral with both endpoint labels explicit. -/
def value (D : Samples J) : Square J → ℂ
  | ⟨i,j,k⟩ => P (D.m i) (D.t i j) (D.t i k)

/-- Splitting the labels preserves the actual integral values. -/
theorem split_value (D : Samples J) :
    Sum.elim D.ordinary (value D ∘ upper) = D.numbers ∘ (split J).symm := by
  funext a
  rcases a with a|⟨i,p⟩
  · rcases a with i|i|i|⟨i,j⟩|⟨i,j⟩ <;> rfl
  rfl

end Third


end OddZeta.V3.Legendre

#lint+ docBlameThm
