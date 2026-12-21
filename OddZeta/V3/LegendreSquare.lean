module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreFields
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreSquare · v3.0.0

Exact equality of fields for all selections with the same unordered
support of third-kind coordinates. No algebraic independence is assumed.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Forms

open Real Set MeasureTheory

variable {m s t a b x : ℝ}


variable {L B : IntermediateField ℚ ℂ} {J : Type*} {u : J → ℝ} {R S : J → J → Prop}

/-- The omitted orientation can be recovered inside any field containing
the first and second coordinates, the algebraic multipliers and the other order. -/
theorem reversed_mem (hm : m ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Ioo (0:ℝ) 1) (has : (A m s:ℂ) ∈ L) (hat : (A m t:ℂ) ∈ L)
    (hfs : (F m s:ℂ) ∈ L) (hgs : (G m s:ℂ) ∈ L)
    (hft : (F m t:ℂ) ∈ L) (hgt : (G m t:ℂ) ∈ L)
    (hp : (P m s t:ℂ) ∈ L) : (P m t s:ℂ) ∈ L := by
  rw [reversed hm hs ⟨ht.1.le,ht.2.le⟩]
  push_cast
  exact L.div_mem (L.add_mem (L.sub_mem (L.mul_mem hat hp) (L.mul_mem (L.add_mem hat hgt) hfs))
    (L.mul_mem (L.add_mem has hgs) hft)) has

/-- At the complete endpoint even the first two kinds suffice. -/
theorem complete_third_mem (hm : m ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1)
    (hat : (A m t:ℂ) ∈ L) (hk : (K m:ℂ) ∈ L) (he : (E m:ℂ) ∈ L)
    (hf : (F m t:ℂ) ∈ L) (hg : (G m t:ℂ) ∈ L) : (P m 1 t:ℂ) ∈ L := by
  rw [complete_third hm ht]
  push_cast
  exact L.div_mem (L.sub_mem (L.mul_mem (L.add_mem hat hg) hk) (L.mul_mem he hf)) hat

/-- Complete triple, all first- and second-kind paths and only those
third-kind paths specified by the ordered relation R. -/
def entries (m : ℝ) (u : J → ℝ) (R : J → J → Prop) : Set ℂ :=
  {z | z = K m ∨ z = E m ∨ z = K (1-m) ∨
    (∃ i, z = F m (u i)) ∨ (∃ i, z = G m (u i)) ∨
    ∃ i j, R i j ∧ z = P m (u i) (u j)}

/-- Entries from completing the second kind at the complementary
parameter and the third kind at every characteristic. -/
def extra (m : ℝ) (u : J → ℝ) : Set ℂ :=
  {z | z = E (1-m) ∨ ∃ i, z = P m 1 (u i)}

/-- Containment of all specified entries in a field. -/
theorem entries_subset :
    entries m u R ⊆ L ↔ (K m:ℂ) ∈ L ∧ (E m:ℂ) ∈ L ∧ (K (1-m):ℂ) ∈ L ∧
      (∀ i, (F m (u i):ℂ) ∈ L) ∧ (∀ i, (G m (u i):ℂ) ∈ L) ∧
      ∀ i j, R i j → (P m (u i) (u j):ℂ) ∈ L := by
  constructor
  · intro h
    exact ⟨h (Or.inl rfl),h (Or.inr (Or.inl rfl)),h (Or.inr (Or.inr (Or.inl rfl))),
      fun i => h (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,rfl⟩)))),
      fun i => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i,rfl⟩))))),
      fun i j hij => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i,j,hij,rfl⟩)))))⟩
  rintro ⟨hk,he,hc,hf,hg,hp⟩ z (rfl|rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩|⟨i,j,hij,rfl⟩)
  · exact hk
  · exact he
  · exact hc
  · exact hf i
  · exact hg i
  exact hp i j hij

/-- Containment depends only on the underlying unordered pairs.
The proof also adjoins every complete extra entry at no cost. -/
theorem entries_extend (hm : m ∈ Ioo (0:ℝ) 1) (hu : ∀ i, u i ∈ Ioo (0:ℝ) 1)
    (ha : (m:ℂ) ∈ algebraicClosure ℚ ℂ) (hb : ∀ i, (u i:ℂ) ∈ algebraicClosure ℚ ℂ)
    (hL : algebraicClosure ℚ ℂ ≤ L) (hT : 2*(π:ℂ)*Complex.I ∈ L)
    (hR : ∀ i j, S i j → R i j ∨ R j i) (h : entries m u R ⊆ L) :
    entries m u S ∪ extra m u ⊆ L := by
  obtain ⟨hk,he,hc,hf,hg,hp⟩ := entries_subset.mp h
  have hA (i : J) := hL (A_mem hm (hu i) ha (hb i))
  apply union_subset
  · refine entries_subset.mpr ⟨hk,he,hc,hf,hg,fun i j hij => ?_⟩
    rcases hR i j hij with h'|h'
    · exact hp i j h'
    exact reversed_mem hm (hu j) (hu i) (hA j) (hA i) (hf j) (hg j) (hf i) (hg i) (hp j i h')
  rintro z (rfl|⟨i,rfl⟩)
  · exact complementary_E_mem hm hL hT hk he hc
  exact complete_third_mem hm (hu i) (hA i) hk he (hf i) (hg i)

/-- Exact field equality for any two choices of orientations and
multiplicities with the same unordered support. No independence assumption. -/
theorem unordered (hm : m ∈ Ioo (0:ℝ) 1) (hu : ∀ i, u i ∈ Ioo (0:ℝ) 1)
    (ha : (m:ℂ) ∈ algebraicClosure ℚ ℂ) (hb : ∀ i, (u i:ℂ) ∈ algebraicClosure ℚ ℂ)
    (hB : algebraicClosure ℚ ℂ ≤ B) (hT : 2*(π:ℂ)*Complex.I ∈ B)
    (hR : ∀ i j, S i j → R i j ∨ R j i) (hS : ∀ i j, R i j → S i j ∨ S j i) :
    B ⊔ IntermediateField.adjoin ℚ (entries m u R) =
      B ⊔ IntermediateField.adjoin ℚ (entries m u S ∪ extra m u) := by
  apply le_antisymm
  · let L := B ⊔ IntermediateField.adjoin ℚ (entries m u S ∪ extra m u)
    have hBL : B ≤ L := le_sup_left
    have hL : entries m u S ∪ extra m u ⊆ L :=
      IntermediateField.adjoin_le_iff.mp le_sup_right
    exact sup_le hBL (IntermediateField.adjoin_le_iff.mpr
      (subset_union_left.trans (entries_extend hm hu ha hb (hB.trans hBL) (hBL hT)
        hS (subset_union_left.trans hL))))
  let L := B ⊔ IntermediateField.adjoin ℚ (entries m u R)
  have hBL : B ≤ L := le_sup_left
  exact sup_le hBL (IntermediateField.adjoin_le_iff.mpr
    (entries_extend hm hu ha hb (hB.trans hBL) (hBL hT) hR
      (IntermediateField.adjoin_le_iff.mp le_sup_right)))

/-- The lower triangle, complementary E and complete P add no entries
to the field generated by the upper triangle and the two earlier kinds. -/
theorem full_square [LinearOrder J] (hm : m ∈ Ioo (0:ℝ) 1)
    (hu : ∀ i, u i ∈ Ioo (0:ℝ) 1)
    (ha : (m:ℂ) ∈ algebraicClosure ℚ ℂ) (hb : ∀ i, (u i:ℂ) ∈ algebraicClosure ℚ ℂ)
    (hB : algebraicClosure ℚ ℂ ≤ B) (hT : 2*(π:ℂ)*Complex.I ∈ B) :
    B ⊔ IntermediateField.adjoin ℚ (entries m u (· ≤ ·)) =
      B ⊔ IntermediateField.adjoin ℚ (entries m u (fun _ _ => True) ∪ extra m u) :=
  unordered hm hu ha hb hB hT (fun i j _ => le_total i j) (fun _ _ _ => Or.inl trivial)


end OddZeta.V3.Legendre.Forms

#lint+ docBlameThm
