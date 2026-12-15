module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowMovingOrders
public import OddZeta.SingleRowChainPool
/-! # OddZeta.SingleRowStrip · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den

/-- A cutoff uniform in the complete range N ≥ n, including arbitrarily
late starts. -/
noncomputable def cubeCut (M : ℕ) : ℕ := ⌊cube M⌋₊

/-- Small primes, endpoint divisors and the shorter-row obstructions
along the actual chain. -/
noncomputable def stripDiscard (k n N : ℕ) : Finset ℕ :=
  ((2*(N+n)/cubeCut (N+n)).primesLE ∪ (n*N).primeFactors) ∪
    chainPool k n N (cubeCut (N+n))

/-- Explicit coefficient for the full discarded weight. -/
noncomputable def stripCost (k : ℕ) : ℝ := 8*log 4+4+4*poolCost k 1

/-- The discarded-weight constant is positive. -/
theorem stripCost_pos (k : ℕ) : 0 < stripCost k := by
  have h := poolCost_pos k 1
  have h' := log_nonneg (by norm_num : (1:ℝ)≤4)
  unfold stripCost
  positivity

/-- Discarded weight is O((N+n)^(2/3)) for all starts N≥n. -/
theorem strip_mass {k n N : ℕ} (hk : 0<k) (hn : 0<n) (hl : n≤N) :
    mass (stripDiscard k n N) ≤ stripCost k*(cube (N+n:ℕ))^2 := by
  let X := N+n
  let M := cubeCut X
  have hX : 0<X := by unfold X; omega
  have hN := hn.trans_le hl
  obtain ⟨hm,hm',_,_⟩ := cube_floor (by exact_mod_cast hX : (1:ℝ)≤X)
  obtain ⟨hs,hcost⟩ := cube_cost hX
  have h₁ : mass (2*X/M).primesLE ≤ 2*log 4*((X:ℝ)/M) := by
    rw [mass,← Chebyshev.theta_eq_sum_primesLE_log]
    refine (Chebyshev.theta_le_log4_mul_x (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left Nat.cast_div_le (log_nonneg (by norm_num))).trans_eq ?_
    push_cast
    ring
  have hd : (X:ℝ)/M ≤ 4*(cube X)^2 := by
    change (X:ℝ)/M + √(X:ℝ) + (M:ℝ)^2 ≤ 4*(cube X)^2 at hcost
    linarith only [hcost,sqrt_nonneg (X:ℝ),sq_nonneg (M:ℝ)]
  have h₂ : mass (n*N).primeFactors ≤ 4*(cube X)^2 := by
    refine (mass_divisors (mul_pos hn hN) (fun _ hp => Nat.prime_of_mem_primeFactors hp)
      (fun _ hp => (Nat.mem_primeFactors.mp hp).2.1)).trans ?_
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
    have h₁ := log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr hn)
      (Nat.cast_le.mpr (by unfold X; omega : n≤X))
    have h₂ := log_le_log (Nat.cast_pos (α:=ℝ) |>.mpr hN)
      (Nat.cast_le.mpr (by unfold X; omega : N≤X))
    linarith only [h₁,h₂,hs,log_sqrt_bound (Nat.cast_pos (α:=ℝ) |>.mpr hX)]
  have h₃ := chain_weight hk hl hm
  have h4 := log_nonneg (by norm_num : (1:ℝ)≤4)
  have hu := pow_le_pow_left₀ (Nat.cast_nonneg _) hm' 2
  rw [stripDiscard,stripCost]
  refine (mass_union_le (Subset.refl _)).trans
    ((add_le_add ((mass_union_le (Subset.refl _)).trans (add_le_add h₁ h₂)) h₃).trans ?_)
  change 2*log 4*((X:ℝ)/M) + 4*(cube X)^2 + 4*poolCost k 1*(M:ℝ)^2 ≤
    (8*log 4+4+4*poolCost k 1)*(cube X)^2
  change (M:ℝ)^2 ≤ (cube X)^2 at hu
  linarith only [mul_le_mul_of_nonneg_left hd h4,mul_le_mul_of_nonneg_left hu
    (poolCost_pos k 1).le]

/-- All input inequalities at a retained prime, without an upper bound
on the ratio N/n. -/
theorem strip_data {k p n N : ℕ} (hn : 0<n) (hl : n≤N)
    (hroom : (orderScale k:ℝ)*(cube (N+n:ℕ))^2 ≤ (N+n:ℕ))
    (hp : p.Prime) (ho : p ∉ stripDiscard k n N) :
    orderScale k<p ∧ N+n<p*p ∧ ¬p ∣ n ∧ ¬p ∣ N ∧
      (p≤N+n → p ∉ smallPrimes k (n/p) (N/p)) := by
  have hX : 0<N+n := by omega
  have hN := hn.trans_le hl
  let M := cubeCut (N+n)
  obtain ⟨hm,hm',_,_⟩ := cube_floor (by exact_mod_cast hX : 1 ≤ ((N+n:ℕ):ℝ))
  have hK := Nat.cast_pos (α:=ℝ) |>.mpr (scale_positive k)
  have hsize := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Nat.cast_nonneg _) hm' 2) hK.le).trans hroom
  rw [stripDiscard,mem_union,mem_union,not_or,not_or] at ho
  have ht : ((N+n:ℕ):ℝ) ≤ orderScale k*((N+n:ℕ):ℝ) :=
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast scale_positive k)
  obtain ⟨hb,hs,_⟩ := beyond hp hm hK hsize (by omega : n<2*(N+n)) ht ho.1.1
  have hd : ¬p ∣ n*N := fun h => ho.1.2 (Nat.mem_primeFactors.mpr
    ⟨hp,h,(mul_pos hn hN).ne'⟩)
  refine ⟨by exact_mod_cast hb,hs,fun h => hd (dvd_mul_of_dvd_left h _),
    fun h => hd (dvd_mul_of_dvd_right h _),?_⟩
  intro hu h
  have hp' : 2*(N+n)/M < p :=
    lt_of_not_ge fun h' => ho.1.1 (Nat.mem_primesLE.mpr ⟨h',hp⟩)
  exact ho.2 (mem_biUnion.mpr ⟨(n/p,N/p),mem_image.mpr
    ⟨p,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hu,hp⟩,hp'⟩,rfl⟩,h⟩)

end OddZeta.SingleRow

#lint+ docBlameThm

