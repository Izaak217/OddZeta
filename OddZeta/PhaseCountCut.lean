module

import Batteries.Tactic.Lint
public import OddZeta.PhaseCountBlocks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseCountCut · v0.3.1

Split a cutoff at the exact lower endpoint of its terminal power window.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Finset Filter Real

namespace PowerWindows

variable {P : ℕ → ℕ → Prop} {Y M : ℕ} {Z C T : ℝ} {S : Finset (ℕ × ℕ)}

/-- Choose the real root exactly, so the lower endpoint drops by the
same logarithmic amount used for the terminal window count. -/
theorem choose_root (hM : 0 < M) (ht : 2 ≤ T) (hy : T^(M+1) ≤ (Y:ℝ)) :
    ∃ Z : ℝ, T ≤ Z ∧ (Y:ℝ) = Z^(M+1) ∧ 2 ≤ ⌊Z^M⌋₊ ∧ ⌊Z^M⌋₊ < Y := by
  have ht₀ : 0 < T := by linarith
  let Z := (Y:ℝ)^((↑(M+1:ℕ):ℝ)⁻¹)
  have he : (Y:ℝ) = Z^(M+1) :=
    (Real.rpow_inv_natCast_pow (Nat.cast_nonneg Y) (Nat.succ_ne_zero M)).symm
  have hz : T ≤ Z := by
    refine le_trans (Real.pow_rpow_inv_natCast ht₀.le (Nat.succ_ne_zero M)).symm.le ?_
    exact Real.rpow_le_rpow (by positivity) hy (by positivity)
  have hz' : 1 < Z := by linarith
  have hz₀ := zero_lt_one.trans hz'
  have hl : (2:ℝ) ≤ Z^M := (ht.trans hz).trans (le_self_pow₀ hz'.le hM.ne')
  have hr : Z^M < (Y:ℝ) := by
    rw [he,pow_succ]
    exact lt_mul_of_one_lt_right (by positivity) hz'
  exact ⟨Z,hz,he,Nat.le_floor (by exact_mod_cast hl),
    Nat.cast_lt.mp ((Nat.floor_le (by positivity)).trans_lt hr)⟩

/-- The terminal block costs a constant times log Z, which is precisely
the gap in logarithms between the top and bottom endpoints. -/
theorem block_log (h : Sparse P M Z) (he : ∀ n e, P n e → e ≤ Search.E n)
    (hY : 2 ≤ Y) (hz : 2 ≤ Z) (hy : (Y:ℝ) = Z^(M+1))
    (hC : 12*((M:ℝ)+1) ≤ C*Real.log 2)
    (hs : ∀ x ∈ S, Z^M ≤ (x.1:ℝ) ∧ x.1 ≤ Y ∧ P x.1 x.2) :
    (S.card:ℝ) ≤ C*Real.log Z := by
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hl := Real.log_nonneg (by linarith : 1 ≤ Z)
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr (block h he hy hs)
  push_cast at h₁
  have hu := offset_log hY
  rw [hy,Real.log_pow,Nat.cast_add,Nat.cast_one] at hu
  apply le_of_mul_le_mul_right _ h₂
  linarith only [mul_le_mul_of_nonneg_right h₁ h₂.le,hu,mul_le_mul_of_nonneg_right hC hl]

/-- Combine the terminal estimate with the induction estimate at the
integer part of the lower endpoint. -/
theorem concatenate (hC : 0 < C) (hz : 2 ≤ Z) (hy : (Y:ℝ) = Z^(M+1))
    (ht : 2 ≤ ⌊Z^M⌋₊)
    (hu : ((S.filter (fun x => Z^M ≤ (x.1:ℝ))).card:ℝ) ≤ C*Real.log Z)
    (hl : ((S.filter (fun x => ¬ Z^M ≤ (x.1:ℝ))).card:ℝ) ≤ C*Real.log ⌊Z^M⌋₊) :
    (S.card:ℝ) ≤ C*Real.log Y := by
  have hz₀ : 0 < Z := by linarith
  have ht' : (0:ℝ) < ⌊Z^M⌋₊ := Nat.cast_pos.mpr (by omega)
  have he := Real.log_le_log ht' (Nat.floor_le (by positivity : 0 ≤ Z^M))
  rw [← card_filter_add_card_filter_not (s:=S) (fun x => Z^M ≤ (x.1:ℝ)),
    Nat.cast_add,hy,Real.log_pow,Nat.cast_add,Nat.cast_one]
  rw [Real.log_pow] at he
  linarith only [hu,hl,mul_le_mul_of_nonneg_left he hC.le]

end PowerWindows

end OddZeta.Search.Phase
end

#lint+ docBlameThm
