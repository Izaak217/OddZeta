module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowClearing
/-! # OddZeta.SingleRowPool · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den PowerSeries

/-- The reduced denominator of the general smaller band coefficient
is cleared by the kth power of a single lcm. -/
theorem seed_clear (k ℓ m : ℕ) :
    (((ℓ+m+1).lcmUpto^k:ℕ):ℚ) * seed k ℓ (m+1) ∈ whole := by
  have h : Over whole (rescale ((ℓ+m+1).lcmUpto:ℚ) (band 1 (ℓ+1) (m+1))) := by
    rw [band,map_prod]
    refine Over.prod fun i hi => ?_
    rw [map_pow]
    apply Over.pow
    apply Over.rescale_geom
    rw [mul_one_div]
    exact quotient_whole (by omega) (dvd_upto (by omega) (by have := mem_range.mp hi; omega))
  rw [Nat.cast_pow,seed,← coeff_rescale]
  exact h k

/-- A polynomial size bound for the normalized coefficient. -/
theorem seed_size (k ℓ m : ℕ) : (seed k ℓ (m+1):ℝ) ≤ (4*((m:ℝ)+1))^k := by
  have he : F m (ℓ+1) = C ((Den.factor m (ℓ+1))^4) * band 1 (ℓ+1) (m+1) := by
    simpa only [rescale_one, RingHom.id_apply] using F_rescale 1 m (by omega : 0<ℓ+1)
  have hz : coeff 0 (band 1 (ℓ+1) (m+1)) = 1 := by
    rw [coeff_zero_eq_constantCoeff,band,map_prod]
    apply prod_eq_one
    intro i _
    rw [map_pow,← coeff_zero_eq_constantCoeff,geom,coeff_mk,pow_zero,one_pow]
  have h := Kernel.Entropy.upper_bound m k (by omega : 0 < ℓ+1)
  rw [he,coeff_C_mul,coeff_C_mul,hz,mul_one,mul_comm _ ((Den.factor m (ℓ+1)) ^ 4)] at h
  have hp : 0 < (Den.factor m (ℓ+1))^4 := by
    have hc := Nat.choose_pos (show m ≤ ℓ+1+m by omega)
    unfold Den.factor
    positivity
  have ht : seed k ℓ (m+1) ≤ (4*((m:ℚ)+1))^k := (mul_le_mul_iff_right₀ hp).mp h
  exact_mod_cast ht

/-- Logarithmic weight of primes obstructing the smaller coefficient. -/
theorem seed_weight (k ℓ m : ℕ) :
    mass (obstruct (seed k ℓ (m+1))) ≤ 4*k*((m:ℝ)+1) + 14*k*((ℓ:ℝ)+m+1) := by
  have h := obstruct_mass (show 0 < seed k ℓ (m+1) from band_pos (Nat.succ_pos ℓ) m k)
    (pow_pos (Nat.lcmUpto_pos _) _) (seed_clear k ℓ m) (seed_size k ℓ m)
  rw [log_pow,Nat.cast_pow,log_pow] at h
  have ht := lcm_cost (ℓ+m+1)
  push_cast at ht
  have hk : 0 ≤ (k:ℝ) := by positivity
  linarith only [h,mul_le_mul_of_nonneg_left ht hk,mul_le_mul_of_nonneg_left
    (log_le_self (by positivity : (0:ℝ) ≤ 4*((m:ℝ)+1))) hk]

/-- The smaller row has a linear bit bound in both shorter indices. -/
theorem row_weight {k m ℓ : ℕ} (hk : 0 < k) (hm : m ≤ ℓ) :
    mass (if ℓ=0 then ∅ else obstruct (R k (ℓ+1) m)) ≤
      zetaReal (k+3)+1 + 2*orderScale k + 14*((k:ℝ)+5)*((ℓ:ℝ)+m+1) := by
  split
  · have := zetaReal_pos (by omega : 1 < k+3)
    rw [mass,sum_empty]
    positivity
  next hℓ =>
    obtain ⟨hp,hb⟩ := smaller_bounds hk (by omega : 2 ≤ ℓ+1) (by omega : m ≤ ℓ+1)
    have hd : (coarse k (ℓ+m+1):ℚ) * R k (ℓ+1) m ∈ whole :=
      more (sharp_coarse (by omega) k) (sharp_row (by omega) (by omega) k)
    have h := obstruct_mass hp (coarse_pos _ _) hd hb
    rw [coarse,Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr (scale_positive _).ne')
      (Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.lcmUpto_ne_zero _))),Nat.cast_pow,log_pow] at h
    have ht := lcm_cost (ℓ+m+1)
    have hζ := zetaReal_pos (by omega : 1 < k+3)
    push_cast at h ht
    linarith only [h,log_le_self (by positivity : (0:ℝ) ≤ orderScale k),
      log_le_self (by positivity : (0:ℝ) ≤ zetaReal (k+3)+1),
      mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ k+5)]

/-- The joint support at one pair of shorter indices. An uncarried
large prime never has zero upper digit ℓ. -/
noncomputable def smallPrimes (k m ℓ : ℕ) : Finset ℕ :=
  obstruct (seed k ℓ (m+1)) ∪ if ℓ=0 then ∅ else obstruct (R k (ℓ+1) m)

/-- Dependence on the fixed Taylor order and grid in the shorter-row cost. -/
noncomputable def poolCost (k A : ℕ) : ℝ :=
  (4*k + zetaReal (k+3)+1 + 2*orderScale k) + 14*(2*k+5)*((A:ℝ)+1)

/-- The per-index support constant is positive. -/
theorem poolCost_pos (k A : ℕ) : 0 < poolCost k A := by
  have := zetaReal_pos (by omega : 1 < k+3)
  unfold poolCost
  positivity

/-- The shorter indices are linked by ℓ=Am+i with i below A. This
gives a linear bound in m, with a constant independent of i. -/
theorem smallPrimes_weight {k A i : ℕ} (hk : 0 < k) (hi : i < A) (m : ℕ) :
    mass (smallPrimes k m (A*m+i)) ≤ poolCost k A*((m:ℝ)+1) := by
  let ℓ := A*m+i
  have hm : m ≤ ℓ := (Nat.le_mul_of_pos_left m (by omega : 0 < A)).trans
    (Nat.le_add_right _ _)
  have hl : (ℓ:ℝ)+m+1 ≤ ((A:ℝ)+1)*((m:ℝ)+1) := by
    exact_mod_cast (show ℓ+m+1 ≤ (A+1)*(m+1) by
      unfold ℓ
      rw [Nat.succ_mul,Nat.mul_succ]
      omega)
  have hζ := zetaReal_pos (by omega : 1 < k+3)
  have ht := mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ 14*(2*k+5))
  have hu : 0 ≤ (zetaReal (k+3)+1 + 2*orderScale k)*m := by positivity
  rw [smallPrimes,poolCost]
  refine (mass_union_le (Subset.refl _)).trans
    ((add_le_add (seed_weight k ℓ m) (row_weight hk hm)).trans ?_)
  linarith only [ht,hu]

/-- Union over exactly the possible pairs of upper digits. -/
noncomputable def pool (k A M : ℕ) : Finset ℕ :=
  (range M).biUnion fun m => (range A).biUnion fun i => smallPrimes k m (A*m+i)

/-- The entire simultaneous seed exclusion costs O(M²), with no loss
of a logarithmic factor and with arbitrary fixed grid and Taylor order. -/
theorem pool_weight {k : ℕ} (hk : 0 < k) (A M : ℕ) :
    mass (pool k A M) ≤ A * poolCost k A * M^2 := by
  rw [pool]
  refine (mass_biUnion _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range M, ∑ _ ∈ range A, poolCost k A * M := by
      refine sum_le_sum fun m hm => (mass_biUnion _ _).trans ?_
      exact sum_le_sum fun i hi => (smallPrimes_weight hk (mem_range.mp hi) m).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast mem_range.mp hm) (poolCost_pos k A).le)
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]; ring

/-- Every actual quotient pair with small first digit appears in the pool. -/
theorem pool_contains {p k A n M : ℕ} (hp : 0 < p) (hA : 0 < A) (hm : n/p < M) :
    smallPrimes k (n/p) (A*n/p) ⊆ pool k A M := by
  have h1 : A*(n/p) ≤ A*n/p := by
    rw [Nat.le_div_iff_mul_le hp,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have h2 : A*n/p < A*(n/p+1) := by
    rw [Nat.div_lt_iff_lt_mul hp,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by rw [mul_comm]; exact Nat.lt_mul_div_succ _ hp) hA
  rw [Nat.mul_succ] at h2
  intro q hq
  refine mem_biUnion.mpr ⟨n/p,mem_range.mpr hm,mem_biUnion.mpr
    ⟨A*n/p-A*(n/p),mem_range.mpr (by omega),?_⟩⟩
  rwa [Nat.add_sub_of_le h1]

end OddZeta.SingleRow

#lint+ docBlameThm

