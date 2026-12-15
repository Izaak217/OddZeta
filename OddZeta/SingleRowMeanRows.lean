module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowMeanDiff
public import OddZeta.SingleRowRetainedZero
/-! # OddZeta.SingleRowMeanRows · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den Filter

/-- Actual residual loss after the cube-root cutoff. -/
noncomputable def omitted (k e X n : ℕ) : Finset ℕ :=
  lost k e n \ discard k 1 X ⌊cube X⌋₊ n e

/-- Only actual failed primes below 4X contribute. -/
theorem omitted_subset {X n : ℕ} (hn : n ∈ Ico X (2*X)) (k e : ℕ) :
    omitted k e X n ⊆ (4*X).primesLE := by
  intro p hp
  exact failed_subset hn (mem_inter.mp (mem_sdiff.mp hp).1).1

/-- Uniform mean input on a dyadic block, with the actual supremum
and a simultaneous modular zero test at every contributing prime. -/
theorem mean_rows {k : ℕ} (hk : 0<k) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ e : ℕ, e ≤ 1 →
      ∀ n ∈ Ico X (2*X),
        diagDeviation k e n ≤ C*(cube X)^2+((k:ℝ)+5)*mass (omitted k e X n) ∧
        ∀ p ∈ omitted k e X n, n%p ∈ diagZeros p e := by
  obtain ⟨K,hK,hscale,hbound⟩ := diagonal_loss hk
  obtain ⟨L,hL,hcenter⟩ := center_error
  let T := max K (envelope 1 1)
  have ht : K ≤ T := le_max_left _ _
  have ht' : 0≤T := by linarith
  have hlog : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨4*K+L,by linarith,?_⟩
  filter_upwards [hlog.eventually (eventually_ge_atTop (120:ℝ)),
    eventually_gt_atTop (1:ℕ),cube_room T] with X hX hx hroom
  intro e he n hn
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hn
  have hn' : 0<n := by omega
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast hx.le
  have he' : (e:ℝ) ≤ log X := by linarith [show (e:ℝ) ≤ 1 by exact_mod_cast he]
  let M := ⌊cube X⌋₊
  obtain ⟨hm,hl,_,_⟩ := cube_floor hx'
  have hsize : T*(M:ℝ)^2 ≤ X :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2) ht').trans hroom
  constructor
  · have h := hbound X hx hX M hm
      ((mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans hsize) e he' n hn
    obtain ⟨a,ha,_⟩ := deviation_max one_pos hn' k e
    refine (diag_sup hn' (hcenter X n hn' h₂ (k+3))).trans ?_
    rw [ha]
    obtain ⟨hs,hcost⟩ := cube_cost (show 0<X by omega)
    unfold omitted
    unfold M at h
    linarith only [h a,mul_le_mul_of_nonneg_left hs hL.le,
      mul_le_mul_of_nonneg_left hcost (by linarith : 0≤K)]
  · intro p hp
    obtain ⟨hm',ho⟩ := mem_sdiff.mp hp
    have hpr := Nat.prime_of_mem_primesLE (omitted_subset hn k e hp)
    let _ : Fact p.Prime := ⟨hpr⟩
    obtain ⟨hb,hs,hf,hr⟩ := retained_data one_pos hn' hx' (by linarith) zero_le_one
      h₂ (by simpa only [one_mul] using he' : (e:ℝ) ≤ 1*log X) hm (le_max_right _ _)
      (hscale.trans ht) hsize hpr ho
    exact retained_zero hn' hb hs hf hr hm'

/-- Exact diagonal dyadic mean estimate, uniform over both stated delays. -/
theorem diagonal_mean {k : ℕ} (hk : 0<k) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℕ in atTop, ∀ e : ℕ, e ≤ 1 →
      ∑ n ∈ Ico X (2*X), diagDeviation k e n ≤ C*(X:ℝ)^((5:ℝ)/3) := by
  obtain ⟨U,hu,h⟩ := mean_rows hk
  have hl := log_nonneg (by norm_num : (1:ℝ)≤4)
  refine ⟨U+((k:ℝ)+5)*2048*log 4,by positivity,?_⟩
  filter_upwards [h] with X hX
  intro e he
  have hm := incidence_four (I:=Ico X (2*X)) (M:=omitted k e X) (X:=X)
    (fun n hn => mem_range.mpr (by have := (mem_Ico.mp hn).2; omega))
    (fun _ hn => omitted_subset hn k e) (fun p hp => by
      let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primesLE hp⟩
      exact ⟨diagZeros p e,diag_zeros p he,fun n hn => (hX e he n hn).2 p⟩)
  refine (sum_le_sum (s:=Ico X (2*X)) (fun n hn => (hX e he n hn).1)).trans ?_
  rw [sum_add_distrib,sum_const,Nat.card_Ico,show 2*X-X=X by omega,nsmul_eq_mul,← mul_sum]
  have heq : (X:ℝ)^((5:ℝ)/3) = X*(cube X)^2 := by
    rw [cube_sq (by positivity),show (5:ℝ)/3=2/3+1 by norm_num,
      Real.rpow_add_of_nonneg (by positivity) (by norm_num) (by norm_num),Real.rpow_one,mul_comm]
  rw [heq]
  linarith only [mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ)≤k+5)]

end OddZeta.SingleRow

#lint+ docBlameThm

