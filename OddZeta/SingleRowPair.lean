module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowLost
/-! # OddZeta.SingleRowPair · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den Filter

/-- J₂ is the central-binomial rate, independently obtained by the
general prime-cell computation and the binomial identity. -/
theorem overlap_two : overlapRate 2 = 2*log 2 := by
  have h := tendsto_nhds_unique (center_limit (by decide : 2 ≤ 2) 1) (Witness.center_two 1)
  rw [binRate_two] at h
  norm_num at h
  linarith

/-- The actual denominator rate on the double grid. -/
theorem height_two (k : ℕ) : heightRate k 1 = 2*((k:ℝ)+3)+4*log 2 := by
  rw [heightRate,show 1+1=2 by decide,overlap_two,binRate_two]
  push_cast
  ring

/-- The rate of the grid denominator for B=2. -/
theorem grid_two : gridRate 1 = 10*log 2 := by
  rw [gridRate,show 1+1=2 by decide,binRate_two]
  ring

/-- The cost rate for the double grid, including both delays of the corollary. -/
theorem cost_two (k : ℕ) : costRate k 1 = 2*((k:ℝ)+3)-6*log 2 := by
  rw [costRate,show 1+1=2 by decide,overlap_two,binRate_two]
  push_cast
  ring

/-- All denominator losses at a pair of nearby rows are charged to one
central binomial and two logarithmic remainders. -/
theorem lost_pair {i j X e : ℕ} (hx : 1 < X) (hX : 1 ≤ log X)
    (hi : i ∈ Ico X (2*X)) (hj : j ∈ Ico X (2*X)) (hij : i < j) (hh : j ≤ i+2)
    (he : (e:ℝ) ≤ log X) (k : ℕ) :
    mass (lost k e i) + mass (lost k e j) ≤ 2*i*log 2 +
      5*(frameCost 1 1 + overlapConstant 1 1)*log X^2 := by
  let h := j-i
  have hp : 0 < i := by have := (mem_Ico.mp hi).1; omega
  have hh1 : 1 ≤ (h:ℝ) := by exact_mod_cast (show 1 ≤ h by unfold h; omega)
  have hh2 : (h:ℝ) ≤ 2 := by exact_mod_cast (show h ≤ 2 by unfold h; omega)
  have hhX : (h:ℝ) ≤ X := hh2.trans (by exact_mod_cast hx)
  have hiX : (i:ℝ) ≤ 2*X := by exact_mod_cast (mem_Ico.mp hi).2.le
  have he' : (e:ℝ) ≤ 1*log X := by linarith
  let F := frame 1 i (span 1 h e)
  have hc : j.centralBinom ∣ F*i.centralBinom := by
    have heq : j=i+h := (Nat.add_sub_of_le hij.le).symm
    have hv := frame_choose (A:=1) (n:=i) (x:=i) (y:=i) (a:=h) (b:=h)
      (M:=span 1 h e) (Or.inr (Or.inl (by omega))) (by unfold span; omega)
    rw [Nat.centralBinom_eq_two_mul_choose,Nat.centralBinom_eq_two_mul_choose,
      show 2*j=i+i+(h+h) by omega,show 2*i=i+i by omega]
    rwa [heq]
  have hc' : F ∣ clearing 1 i h e := dvd_mul_of_dvd_right (dvd_pow dvd_rfl (by decide : 10≠0)) _
  have hu : mass (lost k e i ∪ lost k e j) ≤ log (clearing 1 i h e) + log i.centralBinom := by
    have hcl := clearing_pos one_pos hp h e
    have hi' := Nat.centralBinom_pos i
    rw [← log_mul (by positivity) (by positivity),← Nat.cast_mul]
    apply mass_divisors (Nat.mul_pos hcl hi')
    · intro p hp
      rcases mem_union.mp hp with h | h <;>
        exact Nat.prime_of_mem_primeFactors (mem_inter.mp h).2
    · intro p hp
      rcases mem_union.mp hp with h | h
      · exact dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp (mem_inter.mp h).2).2.1 _
      exact (Nat.mem_primeFactors.mp (mem_inter.mp h).2).2.1.trans
        (hc.trans (Nat.mul_dvd_mul hc' dvd_rfl))
  have hht : budget X h ≤ 5*log X^2 := by
    have hpp : 0 < (h:ℝ) := by linarith
    have hl : log ((X:ℝ)/h) ≤ log X :=
      log_le_log (by positivity)
        (div_le_self (by positivity) hh1)
    rw [budget,entropy]
    nlinarith only [hX,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg h),
      mul_le_mul_of_nonneg_right hh2 (show 0 ≤ 1+log X by linarith)]
  have hm : mass (lost k e i ∩ lost k e j) ≤ overlapConstant 1 1 * budget X h := by
    have hf := failed_overlap (k:=k) one_pos hx hX zero_le_one he' i hi j hj hij
    rw [← Nat.cast_sub hij.le] at hf
    exact (mass_mono (fun _ hp => mem_inter.mpr
      ⟨(mem_inter.mp (mem_inter.mp hp).1).1,(mem_inter.mp (mem_inter.mp hp).2).1⟩)).trans hf
  have hm' : log (clearing 1 i h e) ≤ frameCost 1 1 * budget X h :=
    dyadic_clearing one_pos hp hX zero_le_one hiX hh1 hhX he'
  have hs : mass (lost k e i ∪ lost k e j) + mass (lost k e i ∩ lost k e j) =
      mass (lost k e i) + mass (lost k e j) := by unfold mass; exact sum_union_inter
  linarith only [hu,hs,hm,hm',log_central_le i,
    mul_le_mul_of_nonneg_left hht (frameCost_pos 1 zero_le_one).le,
    mul_le_mul_of_nonneg_left hht (overlap_pos 1 zero_le_one).le]

end OddZeta.SingleRow

#lint+ docBlameThm

