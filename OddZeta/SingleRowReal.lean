module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowCost
public import OddZeta.SingleRowMeanTail
/-! # OddZeta.SingleRowReal · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Filter

/-- The literal set of nonnegative integer orders in a half-open interval
with real endpoints. -/
noncomputable def realInterval (a b : ℝ) := Ico ⌈a⌉₊ ⌈b⌉₊

/-- The endpoint convention is exact, including integral endpoints. -/
theorem mem_realInterval {a b : ℝ} {n : ℕ} :
    n ∈ realInterval a b ↔ a≤n ∧ (n:ℝ)<b := by
  rw [realInterval,mem_Ico,Nat.ceil_le,Nat.lt_ceil]

/-- Exceptional set for an arbitrary deviation on a real dyadic block. -/
noncomputable def realBad (f : ℕ → ℝ) (X Δ : ℝ) : Finset ℕ := by
  classical
  exact (realInterval X (2*X)).filter fun n => Δ≤f n

/-- Eventual assertions on the ceiling apply at large real arguments. -/
theorem eventually_ceiling {P : ℕ → Prop} (h : ∀ᶠ n : ℕ in atTop, P n) :
    ∀ᶠ X : ℝ in atTop, P ⌈X⌉₊ := by
  obtain ⟨Y,hY⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (Y:ℝ)] with X hx
  exact hY _ (Nat.cast_le.mp (hx.trans (Nat.le_ceil X)))

/-- Coverage by one block at an integer endpoint. -/
theorem real_cover (X : ℝ) :
    realInterval X (2*X) ⊆ Ico ⌈X⌉₊ (2*⌈X⌉₊) :=
  Ico_subset_Ico le_rfl (Nat.ceil_le.mpr (by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil X) (by norm_num)))

/-- A dyadic shift by the ceiling costs at most a factor of sixteen
in the cubic tail. -/
theorem real_tail_factor {X Δ : ℝ} (hx : 1≤X) (hd : 0<Δ) (hu : Δ≤X) :
    ((⌈X⌉₊:ℝ)/Δ)^3*(1+log ((⌈X⌉₊:ℝ)/Δ)) ≤
      16*(X/Δ)^3*(1+log (X/Δ)) := by
  have h₀ : (⌈X⌉₊:ℝ) ≤ 2*X := by
    linarith only [hx,Nat.ceil_lt_add_one (by linarith : 0≤X)]
  have h₁ : (⌈X⌉₊:ℝ)/Δ ≤ X/(Δ/2) := by
    rw [show X/(Δ/2)=2*X/Δ by field_simp]
    exact div_le_div_of_nonneg_right h₀ hd.le
  have h₂ := (one_le_div hd).mpr (hu.trans (Nat.le_ceil X))
  have h₃ := log_nonneg h₂
  refine le_trans ?_ (half_tail hd hu)
  exact mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans h₂) h₁ 3)
    (add_le_add_right (log_le_log (zero_lt_one.trans_le h₂) h₁) _) (by positivity)
    (by positivity)

/-- The uniform individual-row bound (raytail) for arbitrary real X,
including the entire range of positive thresholds up to X. -/
theorem individual_rows_real {k A : ℕ} {C : ℝ} (hk : 0<k) (hA : 0<A) (hC : 0≤C) :
    ∃ T : ℝ, 0<T ∧ ∀ᶠ X : ℝ in atTop, ∀ e : ℕ, (e:ℝ)≤C*log X →
      ∀ Δ : ℝ, 0<Δ → Δ≤X →
        ((realBad (fun n => ⨆ a : ℤ, deviation k A e n a) X Δ).card:ℝ) ≤
          T*(X/Δ)^3*(1+log (X/Δ)) := by
  obtain ⟨U,hU,h⟩ := individual_rows hk hA hC
  refine ⟨16*U,by positivity,?_⟩
  filter_upwards [eventually_ceiling h,eventually_ge_atTop (1:ℝ)] with X hX hx
  intro e he Δ hd hu
  have h₀ : realBad (fun n => ⨆ a : ℤ, deviation k A e n a) X Δ ⊆ badRows k A e ⌈X⌉₊ Δ :=
    filter_subset_filter _ (real_cover X)
  have h₁ := he.trans (mul_le_mul_of_nonneg_left
    (log_le_log (show 0<X by linarith) (Nat.le_ceil X)) hC)
  refine (Nat.cast_le.mpr (card_le_card h₀)).trans
    ((hX e h₁ Δ hd (hu.trans (Nat.le_ceil X))).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (real_tail_factor hx hd hu) hU.le]

/-- Both exponential conclusions of the individual-row theorem on
the same exceptional set for arbitrary real X. -/
theorem single_cost_real {k A : ℕ} (hk : 0<k) (hA : 0<A) (e : ℕ) {ε : ℝ}
    (hε : 0<ε) : ∃ T : ℝ, ∀ᶠ X : ℝ in atTop, ∃ I : Finset ℕ,
      (I.card:ℝ) ≤ T ∧ ∀ n ∈ realInterval X (2*X), n ∉ I →
      (∀ a : ℤ, |log (corrected k A e n a).den/n - heightRate k A| < ε) ∧
      0 < least k A e n ∧ |log (least k A e n)/n - costRate k A| < ε := by
  obtain ⟨T,h⟩ := single_cost hk hA e hε
  refine ⟨T,?_⟩
  filter_upwards [eventually_ceiling h] with X hx
  obtain ⟨I,hI,h'⟩ := hx
  exact ⟨I,hI,fun n hn => h' n (real_cover X hn)⟩

end OddZeta.SingleRow

#lint+ docBlameThm

