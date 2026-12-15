module

import Batteries.Tactic.Lint
public import OddZeta.SearchData
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseCountBlocks · v0.3.1

A fixed offset contributes at most four points to a power window.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Finset Filter Real

namespace PowerWindows

variable {P : ℕ → ℕ → Prop} {Y N M : ℕ} {Z : ℝ} {S : Finset (ℕ × ℕ)}

/-- The exact local obstruction to five distinct orders at a fixed offset. -/
def Sparse (P : ℕ → ℕ → Prop) (M : ℕ) (Z : ℝ) : Prop :=
  ∀ e : ℕ, ∀ f : Fin 5 → ℕ,
    (∀ i, Z^M ≤ (f i:ℝ) ∧ (f i:ℝ) ≤ Z^(M+1) ∧ P (f i) e) →
    ¬ Function.Injective f

/-- A fibre violating the four-point bound gives an explicit injection of five orders. -/
theorem fibre (h : Sparse P M Z) (e : ℕ)
    (hs : ∀ x ∈ S, Z^M ≤ (x.1:ℝ) ∧ (x.1:ℝ) ≤ Z^(M+1) ∧ P x.1 x.2) :
    (S.filter (fun x => x.2 = e)).card ≤ 4 := by
  let T := S.filter (fun x => x.2 = e)
  by_contra! ht
  have hcard : Fintype.card (Fin 5) ≤ Fintype.card T := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact ht
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hf (i) : (f i).val ∈ S ∧ (f i).val.2 = e := mem_filter.mp (f i).property
  apply h e (fun i => (f i).val.1)
  · intro i
    exact (hf i).2 ▸ hs _ (hf i).1
  · intro i j hij
    exact f.injective (Subtype.ext (Prod.ext hij ((hf i).2.trans (hf j).2.symm)))

/-- Count all offsets together, including the offset zero. -/
theorem block (h : Sparse P M Z) (he : ∀ n e, P n e → e ≤ Search.E n)
    (hy : (Y:ℝ) = Z^(M+1))
    (hs : ∀ x ∈ S, Z^M ≤ (x.1:ℝ) ∧ x.1 ≤ Y ∧ P x.1 x.2) :
    S.card ≤ 4*(Search.E Y+1) := by
  have hmap (x : ℕ × ℕ) (hx : x ∈ S) : x.2 ∈ range (Search.E Y+1) := by
    obtain ⟨_,hh,hp⟩ := hs x hx
    exact mem_range.mpr (Nat.lt_succ_of_le ((he _ _ hp).trans (Nat.clog_mono_right 2 hh)))
  have hh (x) (hx : x ∈ S) : Z^M ≤ (x.1:ℝ) ∧ (x.1:ℝ) ≤ Z^(M+1) ∧ P x.1 x.2 := by
    obtain ⟨hl,hr,hp⟩ := hs x hx
    exact ⟨hl,(Nat.cast_le.mpr hr).trans_eq hy,hp⟩
  exact (card_le_mul_card_image_of_maps_to (f:=Prod.snd) hmap 4
    (fun e _ => fibre h e hh)).trans_eq (by rw [card_range])

/-- A constant bound for the initial block, also covering orders zero and one. -/
theorem initial (he : ∀ n e, P n e → e ≤ Search.E n)
    (hs : ∀ x ∈ S, x.1 ≤ N ∧ P x.1 x.2) :
    S.card ≤ (N+1)*(Search.E N+1) := by
  have hsub : S ⊆ range (N+1) ×ˢ range (Search.E N+1) := by
    intro x hx
    obtain ⟨hn,hp⟩ := hs x hx
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hn),
      mem_range.mpr (Nat.lt_succ_of_le ((he _ _ hp).trans (Nat.clog_mono_right 2 hn)))⟩
  exact (card_le_card hsub).trans_eq (by rw [card_product,card_range,card_range])

/-- The complete list of allowed offsets is logarithmic in the order. -/
theorem offset_log (hy : 2 ≤ Y) :
    ((Search.E Y:ℝ)+1)*Real.log 2 ≤ 3*Real.log Y := by
  have hY : (2:ℝ) ≤ Y := by exact_mod_cast hy
  have hp : 1 ≤ Search.E Y :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by simpa using (show 1 < Y by omega))
  have ht : 2^(Search.E Y-1) < Y :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp
      (show Search.E Y-1 < Search.E Y by omega)
  have hr : (2:ℝ)^(Search.E Y-1) < Y := by exact_mod_cast ht
  have hl := Real.log_lt_log (by positivity) hr
  rw [Real.log_pow,Nat.cast_sub hp,Nat.cast_one] at hl
  linarith only [hl,Real.log_le_log (by norm_num) hY]

end PowerWindows

end OddZeta.Search.Phase
end

#lint+ docBlameThm
