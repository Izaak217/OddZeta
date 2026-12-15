module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowEnergy
import Mathlib.Tactic.LinearCombination
/-! # OddZeta.SingleRowCoverMean · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

/-- A uniform weight bound on short sets extends to intervals at least
as long as the real width H. Floor and last-block effects cost at most four. -/
theorem cover_mean {a L : ℕ} {H W : ℝ} {w : ℕ → ℝ}
    (hh : 1 ≤ H) (hl : H ≤ L) (hw : 0 ≤ W)
    (hb : ∀ I ⊆ Ico a (a+L), (I.card:ℝ) ≤ H →
      (∀ n ∈ I, ∀ m ∈ I, n<m → (m:ℝ)-n ≤ H) → ∑ n ∈ I, w n ≤ W) :
    ∑ n ∈ Ico a (a+L), w n ≤ (4*L/H)*W := by
  let d := ⌊H⌋₊
  have hd : 0<d := Nat.floor_pos.mpr hh
  have hfloor : (d:ℝ) ≤ H := Nat.floor_le (by linarith)
  have hlow : H ≤ 2*d := by
    have h := Nat.lt_floor_add_one H
    have h' : (1:ℝ) ≤ d := by exact_mod_cast hd
    change H < (d:ℝ)+1 at h
    linarith
  let f := fun n : ℕ => (n-a)/d
  let T := range (L/d+1)
  have hf : ∀ n ∈ Ico a (a+L), f n ∈ T := by
    intro n hn
    obtain ⟨_,hu⟩ := mem_Ico.mp hn
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : n-a≤L)))
  have hspan {j n : ℕ} (hn : n ∈ (Ico a (a+L)).filter (fun x => f x=j)) :
      n ∈ Ico (a+d*j) (a+d*j+d) := by
    obtain ⟨hn,hj⟩ := mem_filter.mp hn
    have ha := (mem_Ico.mp hn).1
    have ht := Nat.div_add_mod (n-a) d
    change (n-a)/d = j at hj
    rw [hj] at ht
    have hm := Nat.mod_lt (n-a) hd
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have hu : ∀ j ∈ T, ∑ n ∈ (Ico a (a+L)).filter (fun x => f x=j), w n ≤ W := by
    intro j _
    refine hb _ (filter_subset _ _) ?_ ?_
    · refine (Nat.cast_le.mpr (card_le_card (fun _ hn => hspan hn))).trans ?_
      rw [Nat.card_Ico,Nat.add_sub_cancel_left]
      exact hfloor
    · intro n hn m hm _
      obtain ⟨hn',_⟩ := mem_Ico.mp (hspan hn)
      obtain ⟨_,hm'⟩ := mem_Ico.mp (hspan hm)
      refine le_trans ?_ hfloor
      rw [sub_le_iff_le_add]
      exact_mod_cast (show m≤d+n by omega)
  have ht := sum_le_sum hu
  rw [sum_fiberwise_of_maps_to hf,sum_const,nsmul_eq_mul] at ht
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ hw)
  rw [show T=range (L/d+1) from rfl,card_range,Nat.cast_add,Nat.cast_one,
    le_div_iff₀ (by linarith : 0<H)]
  have hT : ((L/d:ℕ):ℝ)*d ≤ L := by exact_mod_cast Nat.div_mul_le_self L d
  linarith only [mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (α:=ℝ) (L/d)),hT,hl,
    Nat.cast_nonneg (α:=ℝ) L]

/-- Explicit constant in the short-block bound. -/
noncomputable def blockConstant : ℝ := 1+(log 4*2*2)*(1+3*overlapConstant 1 1)

/-- Simultaneous bound on the sum of all failed-prime weights on every
subset of a dyadic block close enough in diameter and cardinality. -/
theorem short_mass {X k e : ℕ} {I : Finset ℕ} (hx : 1<X) (hX : 120 ≤ log X)
    (he : e≤1) (hi : I ⊆ Ico X (2*X)) (hc : (I.card:ℝ) ≤ meanWidth X)
    (hd : ∀ n ∈ I, ∀ m ∈ I, n<m → (m:ℝ)-n ≤ meanWidth X) :
    ∑ n ∈ I, mass (failed k 1 e n) ≤ blockConstant*X := by
  obtain ⟨hh,_,ht⟩ := mean_width (by exact_mod_cast hx.le : 1 ≤ (X:ℝ)) hX
  have h₁ : 0 < log X := by linarith
  have h₂ : 0 < meanWidth X := by linarith
  have h₃ := overlap_pos 1 (by norm_num : (0:ℝ)≤1)
  have h₄ := log_nonneg (by norm_num : (1:ℝ)≤4)
  refine block_weight (E:=overlapConstant 1 1*(3*meanWidth X*log X))
    (P:=(2*(1+1)*X).primesLE) (U:=log 4*2*2) (V:=3*overlapConstant 1 1)
    (by positivity) (by positivity) (by positivity) (by positivity) ?_
    (fun _ hn => failed_subset (hi hn)) ?_ ?_
  · simpa only [Nat.cast_ofNat] using prime_budget 2 X
  · intro n hn m hm hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact local_overlap hx hX he (hi hn) (hi hm) h (hd n hn m hm h)
    · rw [inter_comm]
      exact local_overlap hx hX he (hi hm) (hi hn) h (hd m hm n hn h)
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2)
      (by positivity : 0 ≤ overlapConstant 1 1*(3*meanWidth X*log X))).trans_eq ?_
    linear_combination 3 * overlapConstant 1 1 * ht

end OddZeta.SingleRow

#lint+ docBlameThm

