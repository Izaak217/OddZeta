module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowDiscard
public import OddZeta.SingleRowBalance
/-! # OddZeta.SingleRowActual · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den

/-- The classical prime-power estimate in a form with a positive coefficient. -/
theorem prime_power_error : ∃ L : ℝ, 0 < L ∧
    ∀ y : ℝ, Chebyshev.psi y - Chebyshev.theta y ≤ L * √y := by
  obtain ⟨L,hL⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  exact ⟨|L|+1,by positivity,fun y => (hL y).trans (mul_le_mul_of_nonneg_right
    (by linarith [le_abs_self L]) (sqrt_nonneg _))⟩

/-- All local conditions for a prime outside the discarded supports. -/
theorem retained_data {k A X M n e p : ℕ} {K C : ℝ} (hA : 0 < A) (hn : 0 < n)
    (hx : 1 ≤ (X:ℝ)) (hX : 1 ≤ log X) (hC : 0 ≤ C)
    (hnX : n < 2*X) (he : (e:ℝ) ≤ C * log X) (hM : 0 < M)
    (hD : envelope A C ≤ K) (hs : (orderScale k : ℝ) ≤ K)
    (hsize : K*(M:ℝ)^2 ≤ X) (hp : p.Prime) (ho : p ∉ discard k A X M n e) :
    orderScale k < p ∧ (A+1)*n+e < p*p ∧ ¬p ∣ frame A n (span A 1 e) ∧
      p ∉ smallPrimes k (n/p) (A*n/p) := by
  have hK : 0 < K := (Nat.cast_pos.mpr (scale_positive k)).trans_le hs
  have hN : (((A+1)*n+e:ℕ):ℝ) ≤ K*X := (index_bound hx hX hC
    (by exact_mod_cast hnX.le) he).trans (mul_le_mul_of_nonneg_right hD (Nat.cast_nonneg _))
  rw [discard,mem_union,mem_union,not_or,not_or] at ho
  obtain ⟨h1,h2,h3⟩ := beyond hp hM hK hsize hnX hN ho.1.1
  refine ⟨by exact_mod_cast hs.trans_lt h1,h2,?_,
    fun h => ho.2 (pool_contains hp.pos hA h3 h)⟩
  intro hd
  exact ho.1.2 (Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_of_dvd_right
    (dvd_pow hd (by decide : 10 ≠ 0)) _,(clearing_pos hA hn 1 e).ne'⟩)

/-- Actual single-row local orders at every large block, simultaneously
for all shifts, all corrections and all thresholds where the cubic bound
is not already trivial. Neither a pair bound nor a local test is assumed. -/
theorem actual_orders {k A : ℕ} {C : ℝ} (hk : 0 < k) (hA : 0 < A) (hC : 0 ≤ C) :
    ∃ K : ℝ, 4 ≤ K ∧ ∀ X : ℕ, 1 < X → 120 ≤ log X →
      ∀ Δ : ℝ, 0 < Δ → Δ ≤ X → K^4*((X:ℝ)/Δ)^3 ≤ X →
      ∀ e : ℕ, (e:ℝ) ≤ C*log X → ∀ n ∈ Ico X (2*X), ∀ a : ℤ,
        LocalOrders (corrected k A e n a).den (center (k+3) (A+1) n)
          (failed k A e n) (2*((k:ℝ)+5)) Δ := by
  obtain ⟨L,hL,hpsi⟩ := prime_power_error
  let U := discardCost k A C L
  let K := 6*U + envelope A C + orderScale k + 4
  have hU : 0 < U := discardCost_pos hC hL k A
  have hD : 0 < envelope A C := by unfold envelope; positivity
  have hs := Nat.cast_pos (α:=ℝ) |>.mpr (scale_positive k)
  have hK : 4 ≤ K := by unfold K; linarith
  refine ⟨K,hK,?_⟩
  intro X hx hX Δ hΔ hΔX hfit e he n hn a
  obtain ⟨hl,hu⟩ := mem_Ico.mp hn
  have hn' : 0 < n := by omega
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  obtain ⟨M,hM,hsize,hcost⟩ := choose_cut (by linarith) hΔ hΔX hK hfit
  have hdata {p : ℕ} := retained_data (p:=p) hA hn' hx' (by linarith) hC hu he hM
    (by unfold K; linarith : envelope A C ≤ K) (by unfold K; linarith : (orderScale k:ℝ) ≤ K)
    hsize
  refine ⟨discard k A X M n e,?_,?_,?_⟩
  · refine (discard_estimate hk hA hn' hx' hX hC (by exact_mod_cast hu.le) he hL hpsi M a).trans ?_
    have hK' : 6*U ≤ K := by unfold K; linarith
    have ht := mul_le_mul_of_nonneg_right hK'
      (by positivity : 0 ≤ (X:ℝ)/M + √(X:ℝ) + (M:ℝ)^2)
    unfold U at ht
    linarith only [ht,hcost]
  · intro p hp ho hm
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨hb,hs',hf,hr⟩ := hdata hp ho
    exact exact_retained hA hn' hk hb hs' hf hr a hm
  · intro p hp ho
    let _ : Fact p.Prime := ⟨(mem_failed.mp hp).2.prime⟩
    obtain ⟨hb,hs',_,_⟩ := hdata (mem_failed.mp hp).2.prime ho
    exact (retained_cap hA hn' hb hs' a).trans_eq (by ring)

/-- The ambient prime support is independent of the delay and block row. -/
theorem failed_subset {k A e X n : ℕ} (hn : n ∈ Ico X (2*X)) :
    failed k A e n ⊆ (2*(A+1)*X).primesLE := by
  intro p hp
  obtain ⟨hl,hm⟩ := mem_failed.mp hp
  refine Nat.mem_primesLE.mpr ⟨hl.trans ?_,hm.prime⟩
  rw [mul_assoc,mul_left_comm]
  exact Nat.mul_le_mul_left _ (mem_Ico.mp hn).2.le

/-- Unconditional intersection estimate for the selected actual row tests. -/
theorem failed_overlap {k A e X : ℕ} {C : ℝ} (hA : 0 < A) (hx : 1 < X)
    (hX : 1 ≤ log X) (hC : 0 ≤ C) (he : (e:ℝ) ≤ C*log X) :
    ∀ n ∈ Ico X (2*X), ∀ m ∈ Ico X (2*X), n < m →
      mass (failed k A e n ∩ failed k A e m) ≤
        overlapConstant A C * (entropy X ((m:ℝ)-n) + log X^2) :=
  dyadic_overlap (k:=k) hA hx hX hC he (failed k A e)
    (fun _ _ _ hp => (mem_failed.mp hp).2)

end OddZeta.SingleRow

#lint+ docBlameThm

