module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowCells

/-! # OddZeta.SingleRowVolume · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Filter Kernel.Den
open scoped Topology

/-- The primes in any chosen finite collection of coarse quotient cells. -/
noncomputable def cells (A n : ℕ) (T : Finset ℕ) : Finset ℕ :=
  (T ×ˢ digits A).biUnion (cell A n)

/-- The finite collection is a disjoint union, including all endpoints. -/
theorem cells_disjoint {A : ℕ} (hA : 0 < A) (n : ℕ) (T : Finset ℕ) :
    (↑(T ×ˢ digits A) : Set (ℕ × ℕ)).PairwiseDisjoint (cell A n) := by
  rintro ⟨m,i⟩ hm ⟨l,j⟩ hl hne
  apply Finset.disjoint_left.mpr
  intro p hp hq
  obtain ⟨hp',hm',hi⟩ := (mem_cell hA (mem_product.mp hm).2).mp hp
  obtain ⟨_,hl',hj⟩ := (mem_cell hA (mem_product.mp hl).2).mp hq
  have hr := Nat.mod_lt n hp'.pos
  exact hne (Prod.ext (hm'.symm.trans hl') ((hi.index hr).symm.trans (hj.index hr)))

/-- Membership in the finite cell union is equivalent to two unit-digit
carries, with the coarse quotient in T. -/
theorem mem_cells {A n p : ℕ} (hA : 0 < A) (T : Finset ℕ) :
    p ∈ cells A n T ↔ p.Prime ∧ n/p ∈ T ∧ p ≤ 2*(n%p) ∧ p ≤ n%p+(A*n)%p := by
  constructor
  · intro hp
    obtain ⟨⟨m,i⟩,hm,hi⟩ := mem_biUnion.mp hp
    obtain ⟨hm',hi'⟩ := mem_product.mp hm
    obtain ⟨hpr,hq,hc⟩ := (mem_cell hA hi').mp hi
    have h := (carry_iff_cell hA (Nat.mod_lt n hpr.pos)).mpr ⟨i,hi',hc⟩
    rw [Nat.mul_mod_mod] at h
    exact ⟨hpr,hq.symm ▸ hm',h⟩
  · rintro ⟨hp,hm,hc,hd⟩
    have h : p ≤ n%p+(A*(n%p))%p := by rwa [Nat.mul_mod_mod]
    obtain ⟨i,hi,ht⟩ := (carry_iff_cell hA (Nat.mod_lt n hp.pos)).mp ⟨hc,h⟩
    exact mem_biUnion.mpr ⟨(n/p,i),mem_product.mpr ⟨hm,hi⟩,(mem_cell hA hi).mpr ⟨hp,rfl,ht⟩⟩

/-- A finite upper support for the union of cells. -/
theorem cells_le {A : ℕ} (hA : 0 < A) (n : ℕ) (T : Finset ℕ) :
    cells A n T ⊆ (2*n).primesLE := by
  intro p hp
  obtain ⟨hpr,_,hc,_⟩ := (mem_cells hA T).mp hp
  exact Nat.mem_primesLE.mpr ⟨hc.trans (Nat.mul_le_mul_left _ (Nat.mod_le _ _)),hpr⟩

/-- The gcd whose logarithm controls the overlap of the two carries. -/
def commonBin (A n : ℕ) : ℕ := Nat.gcd (((A+1)*n).choose n) n.centralBinom

/-- Positivity of the gcd. -/
theorem commonBin_pos (A n : ℕ) : 0 < commonBin A n :=
  Nat.gcd_pos_of_pos_right _ (Nat.centralBinom_pos n)

/-- Every prime power in the gcd is bounded by the full grid range. -/
theorem commonBin_dvd (A n : ℕ) : commonBin A n ∣ ((A+1)*n).lcmUpto :=
  (Nat.gcd_dvd_left _ _).trans (Chebyshev.choose_dvd_lcmUpto (Nat.le_mul_of_pos_left _ (by omega)))

/-- Off the initial segment, the gcd support agrees exactly with the
two-carry cells. Repeated prime powers cannot enter at these primes. -/
theorem commonBin_mem {A M n p : ℕ} (hA : 0 < A) (hM : 0 < M)
    (hn : (A+1)*M*M ≤ n) (hp : p.Prime) (hlo : n/M < p) :
    p ∈ (commonBin A n).primeFactors ↔ p ∈ cells A n (range M) := by
  have hq : n < p*M := (Nat.div_lt_iff_lt_mul hM).mp hlo
  have hm : n/p < M := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by rwa [mul_comm])
  have hmp := ((Nat.le_div_iff_mul_le hM).mpr hn).trans_lt hlo
  have hs : (A+1)*n < p*p := by
    have ht := Nat.mul_lt_mul_of_pos_left hq (show 0 < A+1 by omega)
    rw [mul_left_comm] at ht
    exact ht.trans (Nat.mul_lt_mul_of_pos_left hmp hp.pos)
  have hs' : 2*n < p*p := (Nat.mul_le_mul_right n (by omega : 2 ≤ A+1)).trans_lt hs
  have hz := (commonBin_pos A n).ne'
  let _ : Fact p.Prime := ⟨hp⟩
  have hb : p ∣ ((A+1)*n).choose n ↔ p ≤ n%p + (A*n)%p := by
    rw [Nat.succ_mul, dvd_iff_multiplicity_ne_zero (Nat.choose_ne_zero (by omega)),
      binom_value (by rwa [Nat.succ_mul] at hs)]
    by_cases h : p ≤ n%p + (A*n)%p <;> simp [h]
  have hc : p ∣ n.centralBinom ↔ p ≤ 2*(n%p) := by
    rw [dvd_iff_multiplicity_ne_zero (Nat.centralBinom_ne_zero n),central_value hs']
    by_cases h : p ≤ 2*(n%p) <;> simp [h]
  rw [Nat.mem_primeFactors, mem_cells hA, mem_range]
  rw [commonBin, Nat.dvd_gcd_iff,hb,hc]
  exact ⟨fun x => ⟨hp,hm,x.2.1.2,x.2.1.1⟩, fun x => ⟨hp,⟨x.2.2.2,x.2.2.1⟩,hz⟩⟩

/-- The contribution of a fixed quotient m to the common carry constant. -/
noncomputable def termJ (A m : ℕ) : ℝ :=
  ∑ i ∈ digits A, (endpoint (A+1) m i - endpoint A m i)

/-- The common-carry constant J_B in the normalization of the manuscript. -/
noncomputable def overlapRate (B : ℕ) : ℝ :=
  ∑' m : ℕ, ∑ i ∈ Icc ((B+1)/2) (B-1),
    (1 / ((m:ℝ)+i/B) - 1 / ((m:ℝ)+i/((B-1:ℕ):ℝ)))

/-- Reindex the displayed formula for J_B as a sum of cell lengths. -/
theorem overlapRate_eq {A : ℕ} (hA : 0 < A) :
    overlapRate (A+1) = ∑' m : ℕ, termJ A m := by
  rw [overlapRate, Nat.add_sub_cancel, show A+1+1 = A+2 by omega]
  refine tsum_congr fun m => sum_congr rfl fun i hi => ?_
  have hi' : 0 < i := by have := (mem_Icc.mp hi).1; omega
  rw [endpoint_eq (by omega : 0 < A+1) hi', endpoint_eq hA hi']

/-- Exact cell mass as a difference of Chebyshev functions. -/
theorem cell_mass {A n m i : ℕ} (hi : 0 < i) :
    mass (cell A n (m,i)) = Chebyshev.theta (endpoint (A+1) m i * n) -
      Chebyshev.theta (endpoint A m i * n) := by
  have hs : leftPrimes A n m i ⊆ leftPrimes (A+1) n m i :=
    Nat.primesLE_mono (Nat.floor_mono (mul_le_mul_of_nonneg_right
      (endpoint_le hi m) (Nat.cast_nonneg n)))
  rw [cell,mass,sum_sdiff_eq_sub hs,leftPrimes,leftPrimes,
    ← Chebyshev.theta_eq_sum_primesLE_log,← Chebyshev.theta_eq_sum_primesLE_log,
    ← Chebyshev.theta_eq_theta_coe_floor,← Chebyshev.theta_eq_theta_coe_floor]

/-- The prime number theorem at each fixed positive slope. -/
theorem theta_linear {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => Chebyshev.theta (c*n) / n) atTop (𝓝 c) := by
  have ht := Chebyshev.tendsto_theta_div_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have hh := ht.const_mul c
  rw [mul_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Function.comp_apply]
  field_simp

/-- Each fixed finite collection of quotient cells has its expected limit. -/
theorem cells_limit {A : ℕ} (hA : 0 < A) (T : Finset ℕ) :
    Tendsto (fun n : ℕ => mass (cells A n T)/n) atTop (𝓝 (∑ m ∈ T, termJ A m)) := by
  let f := fun m i (n : ℕ) => mass (cell A n (m,i)) / n
  have ht : ∀ m, ∀ i ∈ digits A,
      Tendsto (f m i) atTop (𝓝 (endpoint (A+1) m i - endpoint A m i)) := by
    intro m i hi
    have hi' : 0 < i := by have := (mem_Icc.mp hi).1; omega
    have hu := theta_linear (c := endpoint (A+1) m i) (by unfold endpoint; positivity)
    have hl := theta_linear (c := endpoint A m i) (by unfold endpoint; positivity)
    refine (hu.sub hl).congr' (Eventually.of_forall fun n => ?_)
    rw [← sub_div, ← cell_mass hi']
  have he := tendsto_finsetSum (f := fun m n => ∑ i ∈ digits A, f m i n) T
    (fun m _ => tendsto_finsetSum (f := f m) (digits A) (ht m))
  refine he.congr' (Eventually.of_forall fun n => ?_)
  change (∑ m ∈ T, ∑ i ∈ digits A, f m i n) = mass (cells A n T)/n
  rw [cells, mass, sum_biUnion (cells_disjoint hA n T), sum_product]
  simp only [f,mass,sum_div]

/-- Disjointness puts a uniform bound on all finite sums of the
nonnegative reciprocal lengths, hence the series is absolutely convergent. -/
theorem termJ_summable {A : ℕ} (hA : 0 < A) : Summable (termJ A) := by
  apply summable_of_sum_le (c := log 4 * 2)
  · exact fun m => sum_nonneg fun i hi => sub_nonneg.mpr (endpoint_le
      (by have := (mem_Icc.mp hi).1; omega) m)
  intro T
  refine le_of_tendsto (cells_limit hA T) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [div_le_iff₀ (by positivity)]
  refine (mass_mono (cells_le hA n T)).trans ?_
  rw [mass, ← Chebyshev.theta_eq_sum_primesLE_log]
  refine (Chebyshev.theta_le_log4_mul_x (by positivity)).trans_eq ?_
  push_cast
  ring

end OddZeta.SingleRow

#lint+ docBlameThm

