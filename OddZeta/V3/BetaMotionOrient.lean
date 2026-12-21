module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionReadings
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-! # Choosing the representative of a transposed inverse rotation · v3.0.0

At every odd level inverse rotation has no fixed nonzero label.
Including transposition gives precisely two elements per orbit,
one in the chosen triangular list. This applies to all odd levels,
with no primality or common-denominator restriction.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

variable {D : Type} {n : ℕ}

/-- A second reversal restores the nonzero rotation index. -/
theorem opposite_opposite (a : Slot n) : opposite (opposite a) = a := by
  have h := index_opposite a
  have h' := index_opposite (opposite a)
  apply Fin.ext
  unfold index at *
  omega

/-- A pole with arbitrary ordered arguments and a nontrivial rotation. -/
abbrev Ordered (n : ℕ) (D : Type) := D × D × Slot n

/-- Transposition followed by inversion of the rotation. -/
def reverse (b : Ordered n D) : Ordered n D := (b.2.1,b.1,opposite b.2.2)

/-- The original ordered triple is recovered after two reversals. -/
theorem reverse_reverse (b : Ordered n D) : reverse (reverse b) = b := by
  simp [reverse,opposite_opposite]

variable [LinearOrder D]

/-- The triangular choice of orientation for an orbit. -/
def retained (b : Ordered n D) : Prop :=
  b.1 < b.2.1 ∨ (b.1 = b.2.1 ∧ 2 * index b.2.2 < n)

/-- On an odd level exactly one of the two orientations is retained. -/
theorem retained_reverse (hn : Odd n) (b : Ordered n D) :
    retained (reverse b) ↔ ¬retained b := by
  obtain ⟨m,hm⟩ := hn
  have h := index_opposite b.2.2
  rcases lt_trichotomy b.1 b.2.1 with hlt|he|hgt
  · simp [retained,reverse,hlt,hlt.ne',not_lt_of_ge hlt.le]
  · simp only [retained,reverse,he,lt_self_iff_false,false_or,true_and]
    omega
  · simp [retained,reverse,hgt,hgt.ne',not_lt_of_ge hgt.le]

/-- Choose the triangular representative of the prescribed ordered triple. -/
def orient (hn : Odd n) (b : Ordered n D) : Pole n D := by
  classical
  exact if h : retained b then ⟨b,h⟩ else ⟨reverse b,(retained_reverse hn b).mpr h⟩

/-- The chosen representative is either the original triple or its reverse. -/
theorem orient_cases (hn : Odd n) (b : Ordered n D) :
    (orient hn b).val = b ∨ (orient hn b).val = reverse b := by
  unfold orient
  split <;> simp

/-- Already retained triples are unchanged. -/
theorem orient_val (hn : Odd n) (b : Pole n D) : orient hn b.val = b := by
  unfold orient
  rw [dite_eq_left (show retained b.val from b.property)]

/-- Both orientations give the same retained entry. -/
theorem orient_reverse (hn : Odd n) (b : Ordered n D) :
    orient hn (reverse b) = orient hn b := by
  apply Subtype.ext
  unfold orient
  by_cases h : retained b
  · rw [dite_eq_left h,dite_eq_right (not_not.mpr h ∘ (retained_reverse hn b).mp)]
    exact reverse_reverse b
  · rw [dite_eq_right h,dite_eq_left ((retained_reverse hn b).mpr h)]

/-- Every orbit has exactly two entries, distinguished by its orientation. -/
def doubleCover (hn : Odd n) : Ordered n D ≃ Pole n D × Bool := by
  classical
  refine
    { toFun := fun b => (orient hn b,if retained b then true else false)
      invFun := fun u => if u.2 then u.1.val else reverse u.1.val
      left_inv := ?_
      right_inv := ?_ }
  · intro b
    by_cases h : retained b
    · simp [orient,h]
    · simp [orient,h,reverse_reverse]
  · rintro ⟨b,c⟩
    have hb : retained b.val := b.property
    have hr : ¬retained (reverse b.val) := fun h => ((retained_reverse hn _).mp h) hb
    cases c <;> simp [orient_reverse,orient_val,hb,hr]

/-- Exactly half the ordered pole entries are retained at an odd level. -/
theorem card_pole [Fintype D] (hn : Odd n) :
    Fintype.card (Pole n D) = (n-1)/2 * (Fintype.card D)^2 := by
  have he := Fintype.card_congr (doubleCover (D := D) hn)
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_prod,Fintype.card_bool] at he
  have hn' : n-1 = ((n-1)/2)*2 := by obtain ⟨m,hm⟩ := hn; omega
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
  rw [← he]
  conv_lhs => rw [hn']
  ring
end OddZeta.V3.Beta

#lint+ docBlameThm
