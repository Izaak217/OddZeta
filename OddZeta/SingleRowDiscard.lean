module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowRetained
/-! # OddZeta.SingleRowDiscard · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den

/-- All excluded primes in a single dyadic-block row. The initial segment
and the small seed pool are common to the block. Only the endpoint
clearing varies with the row and delay. -/
noncomputable def discard (k A X M n e : ℕ) : Finset ℕ :=
  ((2*X/M).primesLE ∪ (clearing A n 1 e).primeFactors) ∪ pool k A M

/-- The fixed coefficient in the short clearing estimate. -/
noncomputable def frameCost (A : ℕ) (C : ℝ) : ℝ := log 2 + 40*cost (envelope A C)

/-- Positivity of the fixed coefficient. -/
theorem frameCost_pos (A : ℕ) {C : ℝ} (hC : 0 ≤ C) : 0 < frameCost A C := by
  have he : 1 ≤ envelope A C := by unfold envelope; linarith [show 0 ≤ (A:ℝ) by positivity]
  have he' := zero_lt_one.trans_le he
  have hd := log_nonneg he
  have h2 := log_pos (show (1:ℝ) < 2 by norm_num)
  have h4 := log_pos (show (1:ℝ) < 4 by norm_num)
  unfold frameCost cost
  positivity

/-- The endpoint support costs at most a constant times the square root
of the block size. This loose form suffices at the cubic threshold. -/
theorem endpoint_mass {A X n e : ℕ} {C : ℝ} (hA : 0 < A) (hn : 0 < n) (hx : 1 ≤ (X:ℝ))
    (hX : 120 ≤ log X) (hC : 0 ≤ C) (hnX : (n:ℝ) ≤ 2*X) (he : (e:ℝ) ≤ C * log X) :
    mass (clearing A n 1 e).primeFactors ≤ 3*frameCost A C*√(X:ℝ) := by
  have h1 : (1:ℝ) ≤ ((1:ℕ):ℝ) := by norm_num
  have hh := dyadic_clearing hA hn (by linarith : 1 ≤ log X) hC hnX h1
    (by simpa only [Nat.cast_one] using hx) he
  rw [Nat.cast_one,budget,entropy,div_one,one_mul] at hh
  have hl : log X^2 ≤ √(X:ℝ) := by
    apply le_sqrt_of_sq_le
    rw [← pow_mul]
    simpa using log_power hx 4 (T:=1) (by norm_num [Nat.factorial]; exact hX)
  have he' : 1+log X+log X^2 ≤ 3*√(X:ℝ) := by nlinarith only [hX,hl]
  have ht := mass_divisors (clearing_pos hA hn 1 e)
    (S:=(clearing A n 1 e).primeFactors) (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (fun _ hp => (Nat.mem_primeFactors.mp hp).2.1)
  rw [mul_assoc,mul_left_comm]
  exact ht.trans (hh.trans (mul_le_mul_of_nonneg_left he' (frameCost_pos _ hC).le))

/-- Total first-order weight of all discarded supports, with the cutoff
parameter M still free. -/
theorem discard_mass {k A X n e : ℕ} {C : ℝ} (hk : 0 < k) (hA : 0 < A) (hn : 0 < n)
    (hx : 1 ≤ (X:ℝ)) (hX : 120 ≤ log X) (hC : 0 ≤ C) (hnX : (n:ℝ) ≤ 2*X)
    (he : (e:ℝ) ≤ C * log X) (M : ℕ) :
    mass (discard k A X M n e) ≤
      2*log 4*((X:ℝ)/M) + 3*frameCost A C*√(X:ℝ) + A*poolCost k A*(M:ℝ)^2 := by
  have h1 : mass (2*X/M).primesLE ≤ 2*log 4*(X/M) := by
    rw [mass,← Chebyshev.theta_eq_sum_primesLE_log]
    refine (Chebyshev.theta_le_log4_mul_x (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left Nat.cast_div_le (log_nonneg (by norm_num))).trans_eq ?_
    push_cast
    ring
  rw [discard]
  refine (mass_union_le (Subset.refl _)).trans (add_le_add ?_ (pool_weight hk A M))
  exact (mass_union_le (Subset.refl _)).trans (add_le_add h1
    (endpoint_mass hA hn hx hX hC hnX he))

/-- Direct sum of the discarded valuation gaps against log p. The only
extra term is the full higher prime-power mass in the smooth multiple. -/
theorem coarse_weight {n k A e N : ℕ} (hA : 0 < A) (hn : 0 < n) (h : (A+1)*n+e ≤ N)
    (a : ℤ) (S : Finset ℕ) :
    (∑ p ∈ S, gap (corrected k A e n a).den (center (k+3) (A+1) n) p * log p) ≤
      log (orderScale k) + ((k:ℝ)+5) * (mass S + (Chebyshev.psi N - Chebyshev.theta N)) := by
  have h1 := order_weight (scale_positive k) S
  have h2 := lcm_weight N S
  have h2n := Nat.mul_le_mul_right n (by omega : 2 ≤ A+1)
  have hq := (sharp_corrected hA hn h k a).trans (sharp_coarse (by omega) k)
  have hw := coarse_center hA (by omega : (A+1)*n ≤ N) k
  calc
    _ ≤ ∑ p ∈ S, (((orderScale k).factorization p : ℝ) * log p +
        ((k:ℝ)+5) * ((N.lcmUpto.factorization p : ℝ) * log p)) := by
      refine sum_le_sum fun p _ => ?_
      refine (mul_le_mul_of_nonneg_right (gap_le (coarse_pos k N) hq hw p)
        (log_natCast_nonneg p)).trans_eq ?_
      rw [coarse,Nat.factorization_mul (scale_positive k).ne'
        (pow_ne_zero _ (Nat.lcmUpto_ne_zero _)),Finsupp.add_apply,Nat.factorization_pow,
        Finsupp.smul_apply,smul_eq_mul]
      push_cast
      ring
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum]
      exact add_le_add ((le_add_of_nonneg_right (mass_nonneg _)).trans h1)
        (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- Real upper bound on the last index occurring in the smooth lcm. -/
theorem index_bound {A X n e : ℕ} {C : ℝ} (hx : 1 ≤ (X:ℝ)) (hX : 1 ≤ log X)
    (hC : 0 ≤ C) (hnX : (n:ℝ) ≤ 2*X) (he : (e:ℝ) ≤ C * log X) :
    (((A+1)*n+e:ℕ):ℝ) ≤ envelope A C * X := by
  have h := (dyadic_span (A:=A) hX hC hnX (by norm_num : 1 ≤ ((1:ℕ):ℝ))
    (by simpa only [Nat.cast_one] using hx) he).2.2.2
  refine le_trans ?_ h
  rw [← Nat.cast_add]
  exact Nat.cast_le.mpr (by rw [Nat.succ_mul]; unfold span; omega)

/-- A square-root estimate with the same fixed dyadic envelope. -/
theorem index_sqrt {D : ℝ} {N X : ℕ} (hd : 1 ≤ D) (h : (N:ℝ) ≤ D * X) :
    √(N:ℝ) ≤ D*√(X:ℝ) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (by linarith) (sqrt_nonneg _),?_⟩
  rw [mul_pow,sq_sqrt (by positivity)]
  exact h.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))

/-- Single constant absorbing all three independent sources of discarded
weight. L is a positive uniform Chebyshev prime-power constant. -/
noncomputable def discardCost (k A : ℕ) (C L : ℝ) : ℝ :=
  orderScale k + ((k:ℝ)+5) *
    (2*log 4 + 3*frameCost A C + A*poolCost k A + L*envelope A C)

/-- Positivity of the total weight coefficient. -/
theorem discardCost_pos {C L : ℝ} (hC : 0 ≤ C) (hL : 0 < L) (k A : ℕ) :
    0 < discardCost k A C L := by
  have hf := frameCost_pos A hC
  have hp := poolCost_pos k A
  have h4 := log_pos (show (1:ℝ) < 4 by norm_num)
  have hd : 0 < envelope A C := by unfold envelope; positivity
  unfold discardCost
  positivity

/-- The full discarded loss is bounded by the initial segment, the seed
pool and the square-root remainder, uniformly over all corrections. -/
theorem discard_estimate {k A X n e : ℕ} {C L : ℝ} (hk : 0 < k) (hA : 0 < A)
    (hn : 0 < n) (hx : 1 ≤ (X:ℝ)) (hX : 120 ≤ log X) (hC : 0 ≤ C)
    (hnX : (n:ℝ) ≤ 2*X) (he : (e:ℝ) ≤ C * log X)
    (hL : 0 < L) (hpsi : ∀ y, Chebyshev.psi y - Chebyshev.theta y ≤ L * √y)
    (M : ℕ) (a : ℤ) :
    (∑ p ∈ discard k A X M n e,
      gap (corrected k A e n a).den (center (k+3) (A+1) n) p * log p) ≤
        discardCost k A C L * ((X:ℝ)/M + √(X:ℝ) + (M:ℝ)^2) := by
  let N := (A+1)*n+e
  let T : ℝ := (X:ℝ)/M + √(X:ℝ) + (M:ℝ)^2
  have h1 : 1 ≤ T := by
    have hs := one_le_sqrt.mpr hx
    unfold T
    linarith only [hs, show (0:ℝ) ≤ X/M by positivity, sq_nonneg (M:ℝ)]
  have h2 : √(X:ℝ) ≤ T := by
    unfold T
    linarith only [show (0:ℝ) ≤ X/M by positivity, sq_nonneg (M:ℝ)]
  have h3 : (M:ℝ)^2 ≤ T := le_add_of_nonneg_left (by positivity)
  have h4 : (X:ℝ)/M ≤ T := by
    unfold T
    linarith only [sqrt_nonneg (X:ℝ), sq_nonneg (M:ℝ)]
  have hD : 1 ≤ envelope A C := by unfold envelope; linarith [Nat.cast_nonneg (α:=ℝ) A]
  have hN : (N:ℝ) ≤ envelope A C * X := index_bound hx (by linarith) hC hnX he
  have hprime := (hpsi N).trans (mul_le_mul_of_nonneg_left
    ((index_sqrt hD hN).trans (mul_le_mul_of_nonneg_left h2 (by linarith))) hL.le)
  have hs := discard_mass hk hA hn hx hX hC hnX he M
  refine (coarse_weight (k:=k) hA hn (le_refl N) a _).trans ?_
  rw [discardCost,add_mul (orderScale k:ℝ),mul_assoc ((k:ℝ)+5)]
  refine add_le_add ((log_le_self (Nat.cast_nonneg _)).trans
    (le_mul_of_one_le_right (by positivity) h1)) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  change mass _ + (Chebyshev.psi N - Chebyshev.theta N) ≤ _ * T
  have hf := frameCost_pos A hC
  have hp := poolCost_pos k A
  have hlog := log_pos (show (1:ℝ) < 4 by norm_num)
  linarith only [hs,hprime,
    mul_le_mul_of_nonneg_left h4 (by positivity : (0:ℝ) ≤ 2*log 4),
    mul_le_mul_of_nonneg_left h2 hf.le,
    mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ A*poolCost k A)]

end OddZeta.SingleRow

#lint+ docBlameThm

