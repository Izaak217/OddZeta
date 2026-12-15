module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowReal
public import OddZeta.SingleRowLocalMean
/-! # OddZeta.SingleRowRealWidth · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Filter

/-- An interval inside an integer block can be padded to the desired
width while remaining inside that block. -/
theorem pad_block {Y a L : ℕ} {t : ℝ} (ha : Y≤a) (hl : a+L≤2*Y)
    (ht : t≤Y) (hw : t≤4*(L:ℝ)) :
    ∃ b r : ℕ, Y≤b ∧ b+r≤2*Y ∧ t≤r ∧ r≤4*L ∧
      Ico a (a+L) ⊆ Ico b (b+r) := by
  let r := min (4*L) Y
  let b := min a (2*Y-r)
  have hr : t≤r := by
    rcases le_total (4*L) Y with h | h
    · rw [show r=4*L from min_eq_left h]
      exact_mod_cast hw
    rwa [show r=Y from min_eq_right h]
  refine ⟨b,r,?_,?_,hr,min_le_left _ _,Ico_subset_Ico ?_ ?_⟩ <;>
    unfold b r <;> omega

/-- Rounding X up to the next integer changes the minimum allowed
width by a factor of at most two. -/
theorem ceil_width {X : ℝ} (hx : 1≤X) (hl : 120≤log X) :
    1≤meanWidth ⌈X⌉₊ ∧ meanWidth ⌈X⌉₊ ≤ (⌈X⌉₊:ℝ) ∧
      meanWidth ⌈X⌉₊ ≤ 2*meanWidth X := by
  have hp : 0<X := by linarith
  have h₀ : (⌈X⌉₊:ℝ) ≤ 2*X := by linarith only [hx,Nat.ceil_lt_add_one hp.le]
  have h₁ := log_le_log hp (Nat.le_ceil X)
  have h₂ : 0<log X := by linarith
  have h₃ := h₂.trans_le h₁
  obtain ⟨hm,_,he⟩ := mean_width (hx.trans (Nat.le_ceil X)) (hl.trans h₁)
  refine ⟨hm,?_,?_⟩
  · exact (le_self_pow₀ hm (by decide : 3≠0)).trans
      ((le_mul_of_one_le_right (by positivity) (show 1≤log ⌈X⌉₊ by linarith)).trans_eq he)
  have h₄ := (div_le_div_of_nonneg_right h₀ h₃.le).trans
    (div_le_div_of_nonneg_left (by positivity) h₂ h₁)
  have hw : 0<meanWidth X := zero_lt_one.trans_le (mean_width hx hl).1
  apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
  rw [meanWidth,meanWidth,mul_pow,cube_pow (by positivity),cube_pow (by positivity)]
  rw [mul_div_assoc] at h₄
  linarith only [h₄,div_pos hp h₂]

/-- Real intervals have the expected half-open cardinality up to one
unit of rounding at their endpoints. -/
theorem real_card {a L : ℝ} (ha : 0≤a) (hl : 2≤L) :
    let I := realInterval a (a+L)
    ⌈a⌉₊ + I.card = ⌈a+L⌉₊ ∧ L ≤ 2*(I.card:ℝ) ∧ (I.card:ℝ) ≤ 2*L := by
  let I := realInterval a (a+L)
  have h₀ := Nat.ceil_mono (show a≤a+L by linarith)
  have h₁ : ⌈a⌉₊+I.card=⌈a+L⌉₊ := by
    rw [show I=Ico ⌈a⌉₊ ⌈a+L⌉₊ from rfl,Nat.card_Ico,Nat.add_sub_of_le h₀]
  have h₂ : (⌈a⌉₊:ℝ)+I.card=⌈a+L⌉₊ := by exact_mod_cast h₁
  refine ⟨h₁,?_,?_⟩
  · linarith only [hl,h₂,Nat.le_ceil (a+L),Nat.ceil_lt_add_one ha]
  linarith only [hl,h₂,Nat.le_ceil a,Nat.ceil_lt_add_one (show 0≤a+L by linarith)]

/-- Padding a real interval of sufficient length enlarges its integer
population by a factor of at most four. -/
theorem real_pad {X a L : ℝ} (hx : 1≤X) (hlog : 120≤log X)
    (ha : X≤a) (hl : a+L≤2*X) (hh : meanWidth X≤L) :
    let I := realInterval a (a+L)
    ∃ b r : ℕ, ⌈X⌉₊≤b ∧ b+r≤2*⌈X⌉₊ ∧ meanWidth ⌈X⌉₊≤r ∧ r≤4*I.card ∧
      (r:ℝ)≤8*L ∧ I ⊆ Ico b (b+r) := by
  let I := realInterval a (a+L)
  have hL := (hlog.trans (mean_width hx hlog).2.1).trans hh
  obtain ⟨h₁,h₂,h₃⟩ := real_card (show 0≤a by linarith) (show 2≤L by linarith)
  obtain ⟨_,h₄,h₅⟩ := ceil_width hx hlog
  have h₆ : ⌈a⌉₊+I.card≤2*⌈X⌉₊ := by
    rw [h₁]
    exact Nat.ceil_le.mpr (by rw [Nat.cast_mul,Nat.cast_ofNat]; linarith [Nat.le_ceil X])
  have h₇ : meanWidth ⌈X⌉₊ ≤ 4*(I.card:ℝ) := by
    linarith only [h₅,hh,h₂]
  obtain ⟨b,r,hb,hr,hwr,hc,hi⟩ := pad_block (Nat.ceil_mono ha) h₆ h₄ h₇
  have hc' : (r:ℝ) ≤ 4*I.card := by exact_mod_cast hc
  rw [h₁] at hi
  exact ⟨b,r,hb,hr,hwr,hc,by linarith only [hc',h₃],hi⟩

end OddZeta.SingleRow

#lint+ docBlameThm

