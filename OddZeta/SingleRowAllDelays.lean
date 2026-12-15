module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowBands
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Order.Floor.Semifield
/-! # OddZeta.SingleRowAllDelays · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Filter

/-- The binary budget in §9.1, including
both roundings and allowing real dyadic endpoints. -/
noncomputable def realBudget (X : ℝ) : ℕ := ⌊X / ⌈logb 2 X⌉₊⌋₊

/-- Restricting to integer endpoints gives exactly the earlier
arithmetic witness budget. -/
theorem realBudget_natCast (X : ℕ) : realBudget X = Witness.budget X := by
  have h : ⌈logb 2 X⌉₊ = Nat.clog 2 X := by
    simpa only [Nat.cast_ofNat] using Real.natCeil_logb_natCast 2 X
  rw [realBudget,h,Nat.floor_div_eq_div,Witness.budget]

/-- The two integer rounding steps preserve the required reciprocal
scale for every real endpoint with log X ≥ 6. -/
theorem real_binary_width {X : ℝ} (hX : 1≤X) (hlog : 6≤log X) :
    BandWidth X (realBudget X) := by
  let L := ⌈log X / log 2⌉₊
  let b := ⌊X / L⌋₊
  have hx : 0<X := zero_lt_one.trans_le hX
  have hl : 0<log X := by linarith
  have h₂ : 1/2 ≤ log 2 := by linarith [log_two_gt_d9]
  have hp : 0<log 2 := by linarith
  have hL : (0:ℝ)<L := (div_pos hl hp).trans_le (Nat.le_ceil _)
  have h₁ : (1:ℝ)≤L := by exact_mod_cast (show 1≤L from Nat.cast_pos.mp hL)
  have h₃ : log X/log 2 ≤ 2*log X := by
    rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left h₂ hl.le]
  have h₄ : (L:ℝ) ≤ 4*log X := by
    unfold L
    linarith only [h₃,hlog,Nat.ceil_lt_add_one (div_pos hl hp).le]
  have h₅ : (L:ℝ)≤X := by
    have h : (L:ℝ)≤3*log X := by
      unfold L
      linarith only [h₃,hlog,Nat.ceil_lt_add_one (div_pos hl hp).le]
    exact h.trans (by simpa only [pow_one] using log_power (T:=3) hX 1 (by norm_num; linarith))
  have hb : (1:ℝ)≤b := by
    exact_mod_cast (Nat.le_floor (show ((1:ℕ):ℝ) ≤ X/L by
      rw [Nat.cast_one,one_le_div hL]; exact h₅))
  have hb' : (0:ℝ)<b := zero_lt_one.trans_le hb
  have h₆ : (b:ℝ)≤X := (Nat.floor_le (div_pos hx hL).le).trans
    (div_le_self hx.le h₁)
  have h₇ : (b:ℝ)*log 2≤X :=
    (mul_le_of_le_one_right hb'.le (show log 2≤1 by linarith [log_two_lt_d9])).trans h₆
  have h₈ : X < ((b:ℝ)+1)*L := (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one (X/L))
  have h₉ := mul_le_mul (show (b:ℝ)+1 ≤ 2*b by linarith) h₄ hL.le (by positivity)
  change BandWidth X b
  refine ⟨mul_pos hb' hp,h₇,(div_le_iff₀ (mul_pos hb' hp)).mpr ?_⟩
  linarith only [h₈,h₉,mul_le_mul_of_nonneg_left h₂
    (show 0≤16*log X*b by positivity)]

/-- The two binary rejection estimates in §9.1 with real endpoints.
The second exceptional set is independent of delay and correction. -/
theorem all_delays_real {k A : ℕ} {C : ℝ} (hk : 0<k) (hA : 0<A) (hC : 0≤C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ X : ℝ in atTop,
      (∀ e : ℕ, (e:ℝ)≤C*log X → ∃ I : Finset ℕ, (I.card:ℝ)≤K*(log X)^4 ∧
        ∀ n ∈ realInterval X (2*X), n ∉ I → ∀ a : ℤ, inBand k A e (realBudget X) n a) ∧
      ∃ I : Finset ℕ, (I.card:ℝ)≤K*(C+1)*(log X)^5 ∧
        ∀ n ∈ realInterval X (2*X), n ∉ I → ∀ e : ℕ, (e:ℝ)≤C*log X →
          ∀ a : ℤ, inBand k A e (realBudget X) n a := by
  obtain ⟨K,hK,h⟩ := band_counts hk hA hC
  refine ⟨K,hK,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (6:ℝ))] with X hh hx hl
  have hp := zero_lt_one.trans_le hx
  obtain ⟨h₁,h₂⟩ := hh _ (real_binary_width hx hl)
  exact ⟨fun e he => ⟨_,h₁ e he,fun _ hn => bandRows_spec hA hp hn⟩,
    _,h₂,fun _ hn => delayRows_spec hA hp hn⟩

/-- Integer-endpoint specialization using the very same witness predicate.
Any correction rule, including nearest-integer rounding, is covered. -/
theorem all_delays {k A : ℕ} {C : ℝ} (hk : 0<k) (hA : 0<A) (hC : 0≤C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ X : ℕ in atTop,
      (∀ e : ℕ, (e:ℝ)≤C*log X → ∃ I : Finset ℕ, (I.card:ℝ)≤K*(log X)^4 ∧
        ∀ n ∈ Ico X (2*X), n ∉ I → ∀ a : ℤ, Witness.band X
          (corrected k A e n a).den (center (k+3) (A+1) n)) ∧
      ∃ I : Finset ℕ, (I.card:ℝ)≤K*(C+1)*(log X)^5 ∧
        ∀ n ∈ Ico X (2*X), n ∉ I → ∀ e : ℕ, (e:ℝ)≤C*log X →
          ∀ a : ℤ, Witness.band X (corrected k A e n a).den (center (k+3) (A+1) n) := by
  obtain ⟨K,hK,h⟩ := all_delays_real hk hA hC
  refine ⟨K,hK,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with X hX
  have hi : realInterval X (2*X) = Ico X (2*X) := by
    rw [realInterval,show 2*(X:ℝ)=(↑(2*X:ℕ):ℝ) by simp only [Nat.cast_mul,Nat.cast_ofNat],
      Nat.ceil_natCast,Nat.ceil_natCast]
  simpa only [hi,realBudget_natCast,inBand,Witness.band] using hX

end OddZeta.SingleRow

#lint+ docBlameThm

