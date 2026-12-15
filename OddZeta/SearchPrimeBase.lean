module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SearchGrid
public import OddZeta.SingleRowStrip
/-! # OddZeta.SearchPrimeBase · v0.3.1 -/

@[expose] public section

namespace OddZeta.Search
open Finset Real

open Kernel Kernel.Den SingleRow

/-- The bad primes in the open carry interval, measured directly on the
reduced denominator of the original row. -/
noncomputable def heavy (n N : ℕ) : Finset ℕ := (Ioo N (N+n)).filter fun p =>
  p.Prime ∧ 7 ≤ (R7 n N).den.factorization p

/-- Exact product K₀ of the bad primes. -/
noncomputable def K0 (n N : ℕ) : ℕ := ∏ p ∈ heavy n N, p

/-- Prime support of the retained no-carry set. -/
noncomputable def persistent (n N : ℕ) : Finset ℕ :=
  (N+n).primesLE \ (stripDiscard 4 n N ∪ (T n N).primeFactors)

/-- Every heavy prime lies in its prescribed open interval. -/
theorem heavy_mem {n N p : ℕ} :
    p ∈ heavy n N ↔ (N<p ∧ p<N+n) ∧ p.Prime ∧ 7 ≤ (R7 n N).den.factorization p := by
  rw [heavy,mem_filter,mem_Ioo]

/-- Positivity of the exceptional modulus. -/
theorem K0_pos (n N : ℕ) : 0<K0 n N :=
  prime_product_pos (fun _ hp => (heavy_mem.mp hp).2.1)

/-- Its logarithm is the sum of the exceptional prime weights. -/
theorem K0_log (n N : ℕ) : log (K0 n N) = mass (heavy n N) := by
  rw [K0,Nat.cast_prod,log_prod (fun _ hp => Nat.cast_ne_zero.mpr
    (heavy_mem.mp hp).2.1.ne_zero)]
  rfl

/-- Positivity of the minimum grid denominator. -/
theorem qmin_pos {n : ℕ} (hn : 0<n) (N : ℕ) : 0 < qmin n N := by
  rw [← q_beta hn N,q]
  exact Rat.den_pos _

/-- Original rational correction reinterpreted on the doubled grid at
the same free starting point. -/
theorem q_moving (n N : ℕ) (a : ℤ) : q n N a = (moving 4 n N a).den := by
  rw [q,moving,← Q_twice,Nat.cast_mul,Nat.cast_ofNat,
    mul_div_mul_left _ _ (by norm_num : (2:ℚ) ≠ 0)]
  rfl

/-- At every heavy prime the original grid order is at most five. -/
theorem heavy_grid {n N p : ℕ} (hn : 0<n) (hl : n≤N) (h : p ∈ heavy n N) :
    (base n n).factorization p ≤ 5 := by
  obtain ⟨⟨hp,_⟩,hpr,_⟩ := heavy_mem.mp h
  let _ : Fact p.Prime := ⟨hpr⟩
  have hs : 2*n < p*p := (show 2*n < 2*p by omega).trans_le
    (Nat.mul_le_mul_right p hpr.two_le)
  rw [double_order hn (Nat.not_dvd_of_pos_of_lt hn (by omega)) hs]
  have hc := central_cap hs
  omega

/-- An order of at least seven cannot be removed by any integer
correction. This argument uses the actual minimum denominator. -/
theorem heavy_order {n N p : ℕ} (hn : 0<n) (hl : n≤N) (h : p ∈ heavy n N) :
    7 ≤ (qmin n N).factorization p := by
  obtain ⟨a,ha⟩ := qmin_attained hn N
  obtain ⟨_,hp,hv⟩ := heavy_mem.mp h
  let y := (2*a:ℚ)/base n n
  have ht : p^7 ∣ (moving 4 n N a - y).den := by
    rw [moving,show (2*a:ℚ)/base n n = y from rfl,add_sub_cancel_right]
    exact (hp.pow_dvd_iff_le_factorization (Rat.den_ne_zero _)).mpr hv
  rcases power_in_one hp ht with hq | hy
  · rw [← ha,q_moving]
    exact (hp.pow_dvd_iff_le_factorization (Rat.den_ne_zero _)).mp hq
  have h' := (hp.pow_dvd_iff_le_factorization (base_pos n hn).ne').mp
    (hy.trans (correction_dvd hn a))
  have h'' := heavy_grid hn hl h
  omega

/-- A prime in the open interval necessarily carries in T.
This keeps its contribution disjoint from the persistent primes. -/
theorem heavy_carries {n N : ℕ} (hl : n≤N) :
    heavy n N ⊆ (T n N).primeFactors := by
  intro p hp
  obtain ⟨⟨h1,h2⟩,hpr,_⟩ := heavy_mem.mp hp
  rw [T,← Nat.choose_symm_add]
  exact Nat.mem_primeFactors.mpr ⟨hpr,hpr.dvd_choose_add h1 (by omega) h2.le,
    Nat.choose_ne_zero (by omega)⟩

end OddZeta.Search

#lint+ docBlameThm

