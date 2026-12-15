module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowRates
/-! # OddZeta.SingleRowLost · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den

/-- On the double grid only the central-binomial support can lose an
order at a retained prime. -/
noncomputable def lost (k e n : ℕ) : Finset ℕ :=
  failed k 1 e n ∩ n.centralBinom.primeFactors

/-- A retained prime outside the restricted missing set has exact order. -/
theorem diagonal_exact {p n k e : ℕ} [hp : Fact p.Prime] (hn : 0 < n) (hk : 0 < k)
    (hb : orderScale k < p) (hs : 2*n+e < p*p) (hf : ¬p ∣ frame 1 n (span 1 1 e))
    (hr : p ∉ smallPrimes k (n/p) (1*n/p)) (a : ℤ) (hm : p ∉ lost k e n) :
    (corrected k 1 e n a).den.factorization p = (center (k+3) 2 n).factorization p := by
  by_cases ht : p ∈ failed k 1 e n
  · have hh := (mem_failed.mp ht).1
    have hd : ¬p ∣ n.centralBinom := fun hd => hm (mem_inter.mpr
      ⟨ht,Nat.mem_primeFactors.mpr ⟨hp.out,hd,Nat.centralBinom_ne_zero n⟩⟩)
    have hc : n%p+(1*n)%p < p := by
      by_contra! hc
      rw [one_mul,← two_mul] at hc
      apply hd
      rw [dvd_iff_multiplicity_ne_zero (Nat.centralBinom_ne_zero n),
        central_value (by omega),ite_eq_left hc]
      exact one_ne_zero
    rw [center_on one_pos (by omega) hh k,ite_eq_right (not_le.mpr hc)]
    exact regular_order one_pos hn hk hb hs hh hf hc hr a
  exact exact_retained one_pos hn hk hb hs hf hr a ht

/-- Simultaneous estimate of the absolute logarithmic discrepancy in terms
of a free cutoff and the actual retained missing support. -/
theorem diagonal_loss {k : ℕ} (hk : 0 < k) :
    ∃ K : ℝ, 4 ≤ K ∧ (orderScale k:ℝ) ≤ K ∧ ∀ X : ℕ, 1 < X → 120 ≤ log X →
      ∀ M : ℕ, 0 < M → K*(M:ℝ)^2 ≤ X → ∀ e : ℕ, (e:ℝ) ≤ log X →
      ∀ n ∈ Ico X (2*X), ∀ a : ℤ,
      deviation k 1 e n a ≤ K*((X:ℝ)/M + √(X:ℝ) + (M:ℝ)^2) +
        ((k:ℝ)+5)*mass (lost k e n \ discard k 1 X M n e) := by
  obtain ⟨L,hL,hpsi⟩ := prime_power_error
  let U := discardCost k 1 1 L
  let K := U + envelope 1 1 + orderScale k + 4
  have hU : 0 < U := discardCost_pos zero_le_one hL k 1
  have hD : 0 < envelope 1 1 := by unfold envelope; positivity
  have hs := Nat.cast_pos (α:=ℝ) |>.mpr (scale_positive k)
  have hK : 4 ≤ K := by unfold K; linarith
  have hK' : (orderScale k:ℝ) ≤ K := by unfold K; linarith
  refine ⟨K,hK,hK',?_⟩
  intro X hx hX M hM hsize e he n hn a
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  have hn' : 0 < n := by omega
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have he' : (e:ℝ) ≤ 1*log X := by linarith
  have hdata {p : ℕ} := retained_data (p:=p) one_pos hn' hx' (by linarith)
    zero_le_one hu he' hM (by unfold K; linarith : envelope 1 1 ≤ K) hK' hsize
  let S := discard k 1 X M n e
  let T := K*((X:ℝ)/M + √(X:ℝ) + (M:ℝ)^2)
  have ho : LocalOrders (corrected k 1 e n a).den (center (k+3) 2 n)
      (lost k e n \ S) (2*((k:ℝ)+5)) (2*T) := by
    refine ⟨S,?_,?_,?_⟩
    · rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      refine (discard_estimate hk one_pos hn' hx' hX zero_le_one
        (by exact_mod_cast hu.le) he' hL hpsi M a).trans ?_
      exact mul_le_mul_of_nonneg_right (show U ≤ K by unfold K; linarith) (by positivity)
    · intro p hp ho hm
      let _ : Fact p.Prime := ⟨hp⟩
      obtain ⟨hb,hs',hf,hr⟩ := hdata hp ho
      exact diagonal_exact hn' hk hb hs' hf hr a (fun h => hm (mem_sdiff.mpr ⟨h,ho⟩))
    · intro p hp ho
      have hpr := (mem_failed.mp (mem_inter.mp (mem_sdiff.mp hp).1).1).2.prime
      let _ : Fact p.Prime := ⟨hpr⟩
      obtain ⟨hb,hs',_,_⟩ := hdata hpr ho
      exact (retained_cap one_pos hn' hb hs' a).trans_eq (by ring)
  rw [deviation_eq]
  refine (ho.deviation (Rat.den_pos _) (center_pos (by omega) _ _) (by positivity)).trans_eq ?_
  unfold T S
  ring

end OddZeta.SingleRow

#lint+ docBlameThm

