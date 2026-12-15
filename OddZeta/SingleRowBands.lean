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
public import OddZeta.SingleRowWitness
/-! # OddZeta.SingleRowBands · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Filter

/-- The closed binary band at an arbitrary exponent b, tested directly
on the original center and the actual reduced denominator. -/
def inBand (k A e b n : ℕ) (a : ℤ) : Prop :=
  let W := center (k+3) (A+1) n
  let q := (corrected k A e n a).den
  W ≤ 2^b*q ∧ q ≤ 2^b*W

/-- An exceptional set common to all corrections at one delay. -/
noncomputable def bandRows (k A e b : ℕ) (X : ℝ) :=
  realBad (fun n => ⨆ a : ℤ, deviation k A e n a) X (b*log 2)

/-- The union over every delay up to C log X. -/
noncomputable def delayRows (k A b : ℕ) (C X : ℝ) :=
  (range (⌊C*log X⌋₊+1)).biUnion fun e => bandRows k A e b X

/-- Every correction at a row outside the one-delay set passes the
closed band test, including a potential equality at an endpoint. -/
theorem bandRows_spec {k A e b n : ℕ} {X : ℝ} (hA : 0<A) (hx : 0<X)
    (hn : n ∈ realInterval X (2*X)) (ho : n ∉ bandRows k A e b X) :
    ∀ a : ℤ, inBand k A e b n a := by
  have hn' := Nat.cast_pos.mp (hx.trans_le (mem_realInterval.mp hn).1)
  intro a
  by_contra h
  apply ho
  obtain ⟨z,hz,hm⟩ := deviation_max hA hn' k e
  refine mem_filter.mpr ⟨hn,?_⟩
  change b*log 2 ≤ ⨆ a : ℤ, deviation k A e n a
  rw [hz]
  refine le_trans ?_ (hm a)
  rw [deviation_eq]
  exact outside_band (Rat.den_pos (corrected k A e n a))
    (center_pos (by omega : 1≤A+1) (k+3) n) h

/-- The delay union works even when both the delay and the correction
are chosen separately at every row. -/
theorem delayRows_spec {k A b n : ℕ} {C X : ℝ} (hA : 0<A) (hx : 0<X)
    (hn : n ∈ realInterval X (2*X)) (ho : n ∉ delayRows k A b C X) :
    ∀ e : ℕ, (e:ℝ)≤C*log X → ∀ a : ℤ, inBand k A e b n a := by
  intro e he
  apply bandRows_spec hA hx hn
  exact fun h => ho (mem_biUnion.mpr ⟨e,mem_range.mpr
    (Nat.lt_succ_of_le (Nat.le_floor he)),h⟩)

/-- The only size inputs used by the binary test. -/
def BandWidth (X : ℝ) (b : ℕ) : Prop :=
  0<b*log 2 ∧ b*log 2≤X ∧ X/(b*log 2) ≤ 16*log X

/-- Simultaneous cardinalities in §9.1. The same fourth-power bound
holds at each allowed delay for all integer corrections. Taking their
union costs only one additional power of the logarithm. -/
theorem band_counts {k A : ℕ} {C : ℝ} (hk : 0<k) (hA : 0<A) (hC : 0≤C) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ X : ℝ in atTop, ∀ b : ℕ, BandWidth X b →
      (∀ e : ℕ, (e:ℝ)≤C*log X → ((bandRows k A e b X).card:ℝ) ≤ K*(log X)^4) ∧
      ((delayRows k A b C X).card:ℝ) ≤ K*(C+1)*(log X)^5 := by
  obtain ⟨T,hT,h⟩ := individual_rows_real hk hA hC
  let K := T*16^4
  have hK : 0<K := by unfold K; positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [h,tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with X hx hl
  intro b hb
  obtain ⟨hd,hu,hr⟩ := hb
  let D : ℝ := b*log 2
  have hp : 0<X/D := div_pos (hd.trans_le hu) hd
  have h₁ (e : ℕ) (he : (e:ℝ)≤C*log X) :
      ((bandRows k A e b X).card:ℝ) ≤ K*(log X)^4 := by
    refine (hx e he D hd hu).trans ?_
    calc
      _ ≤ T*(X/D)^3*(X/D) := mul_le_mul_of_nonneg_left
        (by linarith only [log_le_sub_one_of_pos hp]) (by positivity)
      _ = T*(X/D)^4 := by ring
      _ ≤ T*(16*log X)^4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hr 4) hT.le
      _ = _ := by unfold K; ring
  refine ⟨h₁,?_⟩
  have hl' := zero_lt_one.trans_le hl
  have hs : (⌊C*log X⌋₊:ℝ) ≤ C*log X := Nat.floor_le (by positivity)
  rw [delayRows]
  have h₂ : ((range (⌊C*log X⌋₊+1)).biUnion (fun e => bandRows k A e b X)).card ≤
      ∑ e ∈ range (⌊C*log X⌋₊+1), (bandRows k A e b X).card := card_biUnion_le
  refine (Nat.cast_le.mpr h₂).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (g:=fun _ => K*(log X)^4) (fun e he =>
    h₁ e ((Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp he))).trans hs))).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add_one]
  exact (mul_le_mul_of_nonneg_right
    (show (⌊C*log X⌋₊:ℝ)+1≤(C+1)*log X by linarith only [hs,hl])
    (by positivity)).trans_eq (by ring)

end OddZeta.SingleRow

#lint+ docBlameThm

