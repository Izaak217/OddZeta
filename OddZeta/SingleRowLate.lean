module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowPair
/-! # OddZeta.SingleRowLate · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Filter
open scoped Topology

/-- Every fixed delay admits a uniform small error apart from the cost
of its restricted missing-prime set. -/
theorem diagonal_late {k : ℕ} (hk : 0 < k) (e : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ Ico X (2*X), ∀ a : ℤ,
      deviation k 1 e n a ≤ ε*X + ((k:ℝ)+5)*mass (lost k e n) := by
  obtain ⟨K,hK,_,hh⟩ := diagonal_loss hk
  let δ := min ε 1
  have hd : 0 < δ := lt_min hε one_pos
  have he : δ ≤ ε := min_le_left _ _
  have h1 : δ ≤ 1 := min_le_right _ _
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (1:ℕ),
    hl.eventually (eventually_ge_atTop 120),hl.eventually (eventually_ge_atTop (e:ℝ)),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop ((3*K)^4*(1/δ)^3))] with X hx hX he' hsize
  have hp : 0 < (X:ℝ) := by positivity
  have hfit : (3*K)^4*((X:ℝ)/(δ*X))^3 ≤ X := by
    rwa [show (X:ℝ)/(δ*X)=1/δ by field_simp]
  obtain ⟨M,hM,hm,hcost⟩ := choose_cut hp (by positivity : 0 < δ*X)
    (mul_le_of_le_one_left hp.le h1) (by linarith : 4 ≤ 3*K) hfit
  have hn : K*(M:ℝ)^2 ≤ X :=
    (mul_le_mul_of_nonneg_right (by linarith : K ≤ 3*K) (sq_nonneg _)).trans hm
  intro n hmem a
  refine (hh X hx hX M hM hn e he' n hmem a).trans (add_le_add ?_
    (mul_le_mul_of_nonneg_left (mass_mono sdiff_subset) (by positivity)))
  linarith only [hcost,mul_le_mul_of_nonneg_right he hp.le]

/-- At least one of two rows in a triple has a uniform large denominator.
The pair may depend on the starting index X. -/
theorem strong_pair {k : ℕ} (hk : 0 < k) (e : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ i j : ℕ, X ≤ i → i < j → j ≤ X+2 →
      ∃ r ∈ ({i,j}:Finset ℕ), ∀ a : ℤ,
        (heightRate k 1 - ((k:ℝ)+5)*log 2 - ε)*X ≤ log (corrected k 1 e r a).den := by
  let δ := min (ε/3) 1
  have hd : 0 < δ := lt_min (by positivity) one_pos
  have he : δ ≤ ε/3 := min_le_left _ _
  have h1 : δ ≤ 1 := min_le_right _ _
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have hH : 0 ≤ heightRate k 1-δ := by rw [height_two]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  let B := 5*(frameCost 1 1+overlapConstant 1 1)
  let F := ((k:ℝ)+5)*(4*log 2+B)/δ
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hw : Tendsto (fun n : ℕ => log (center (k+3) 2 n)/n)
      atTop (𝓝 (heightRate k 1)) := center_limit (by decide) _
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hw.eventually
    (lt_mem_nhds (by linarith : heightRate k 1 - δ < heightRate k 1)))
  filter_upwards [eventually_gt_atTop (2:ℕ),eventually_ge_atTop N,diagonal_late hk e hd,
    hl.eventually (eventually_ge_atTop 1),hl.eventually (eventually_ge_atTop (e:ℝ)),
    hl.eventually (eventually_ge_atTop (F*(3:ℕ).factorial))] with X hx hN' hq hlX he' hsize
  intro i j hi hij hj
  have hp : 0 < (X:ℝ) := by positivity
  have hm (n : ℕ) (hn : n ∈ ({i,j}:Finset ℕ)) (a : ℤ) :
      (heightRate k 1-δ)*X - (δ*X+((k:ℝ)+5)*mass (lost k e n)) ≤
        log (corrected k 1 e n a).den := by
    simp only [mem_insert,mem_singleton] at hn
    have hXn : X ≤ n := by omega
    have h0 := hN n (hN'.trans hXn)
    have hn' : 0 < n := by omega
    have h3 := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hXn) hH).trans
      ((lt_div_iff₀ (Nat.cast_pos.mpr hn')).mp h0).le
    have hv := hq n (mem_Ico.mpr ⟨hXn,by omega⟩) a
    rw [deviation_eq] at hv
    have ht := (abs_sub_le_iff.mp hv).2
    change log (center (k+3) 2 n) - _ ≤ _ at ht
    linarith only [h3,ht]
  have hw' := lost_pair (j:=j) (by omega) hlX (mem_Ico.mpr ⟨hi,by omega⟩)
    (mem_Ico.mpr ⟨by omega,by omega⟩) hij (by omega) he' k
  have hu := log_power (by exact_mod_cast (show 1 ≤ X by omega) : 1 ≤ (X:ℝ)) 2 hsize
  unfold F at hu
  rw [div_mul_eq_mul_div,div_le_iff₀ hd] at hu
  have hi' : (i:ℝ) ≤ X+2 := by exact_mod_cast (show i ≤ X+2 by omega)
  have hs : 2*i*log 2 ≤ 2*X*log 2 + 4*log 2*log X^2 := by
    linarith only [mul_le_mul_of_nonneg_right hi' h2.le,
      mul_le_mul_of_nonneg_left (one_le_pow₀ hlX (n:=2)) h2.le]
  have hhi : ((k:ℝ)+5)*(mass (lost k e i)+mass (lost k e j)) ≤
      ((k:ℝ)+5)*2*X*log 2 + δ*X := by
    change _ ≤ 2*i*log 2+B*log X^2 at hw'
    linarith only [hu,mul_le_mul_of_nonneg_left (hw'.trans (add_le_add hs le_rfl))
      (by positivity : (0:ℝ) ≤ k+5)]
  let U := (heightRate k 1 - ((k:ℝ)+5)*log 2 - ε)*X
  by_cases h : ∀ a : ℤ, U ≤ log (corrected k 1 e i a).den
  · exact ⟨i,by simp,h⟩
  push Not at h
  obtain ⟨a,ha⟩ := h
  refine ⟨j,by simp,fun b => ?_⟩
  unfold U at ha
  linarith only [ha,hm i (by simp) a,hm j (by simp) b,hhi,
    mul_le_mul_of_nonneg_right he hp.le,mul_pos hd hp]

end OddZeta.SingleRow

#lint+ docBlameThm

