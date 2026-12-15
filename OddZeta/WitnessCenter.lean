module

import Batteries.Tactic.Lint
public import OddZeta.SingleRow
public import OddZeta.CoefficientBounds
public import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # OddZeta.WitnessCenter · v0.3.1

The logarithmic center in §§5.3 and 9.1. For a divisor of the running
lcm, removing repeated prime powers costs at most ψ − θ. This suffices
for the complete limit on the original grid, without a prime cutoff.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Witness

open Asym Kernel Filter Finset
open scoped Topology

open Real

/-- The entropy contribution H_B of the binomial factor. -/
def binRate (B : ℕ) : ℝ := (B:ℝ)*log B - ((B:ℝ)-1)*log ((B:ℝ)-1)

/-- Scaling the argument of an integer sequence by a fixed positive integer. -/
theorem scale_limit {a : ℕ → ℝ} {c : ℝ} (h : Tendsto (fun n => a n/n) atTop (𝓝 c))
    {B : ℕ} (hB : 0 < B) :
    Tendsto (fun n : ℕ => a (B*n)/n) atTop (𝓝 ((B:ℝ)*c)) := by
  have ht : Tendsto (fun n : ℕ => B*n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hB) tendsto_id
  refine ((h.comp ht).const_mul (B:ℝ)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Function.comp_apply,Nat.cast_mul]
  field_simp

/-- The entropy estimate evaluated on a ray, before dividing by the order. -/
theorem bin_finite {B n : ℕ} (hB : 2 ≤ B) (hn : 0 < n) :
    log ((B*n).choose n) ≤ binRate B * n ∧
    binRate B * n ≤ log ((B*n).choose n) + log (B*n+1:ℕ) := by
  let A := B-1
  have ha : 0 < A := by unfold A; omega
  have hb : 0 < B := by omega
  have hu := Nat.mul_pos ha hn
  have he : A*n+n = B*n := by
    rw [← Nat.succ_mul, show A.succ = B by unfold A; omega]
  have hs := Entropy.entropy_bounds hu hn
  have hi : ((A*n+n:ℕ):ℝ) * binEntropy (Entropy.fraction (A*n) n) =
      binRate B * n := by
    rw [Entropy.entropy_formula hu hn, he, Nat.cast_mul, Nat.cast_mul,
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
    have hA : (A:ℝ) = (B:ℝ)-1 := by unfold A; rw [Nat.cast_sub (by omega),Nat.cast_one]
    rw [binRate,hA]
    ring
  rwa [hi,he] at hs

/-- The normalized logarithm of the binomial coefficient tends to H_B
for every fixed B at least two. -/
theorem bin_limit {B : ℕ} (hB : 2 ≤ B) :
    Tendsto (fun n : ℕ => log ((B*n).choose n) / n) atTop (𝓝 (binRate B)) := by
  have hl : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hlow := (tendsto_const_nhds (x := binRate B)).sub (hl.const_mul 2)
  rw [mul_zero,sub_zero] at hlow
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop B] with n hn
    have hn' : 0 < n := by omega
    have hb : B*n+1 ≤ n^2 := by
      have he := Nat.mul_le_mul_right n hn
      rw [Nat.succ_mul] at he
      rw [pow_two]
      omega
    have ht := log_le_log (Nat.cast_pos.mpr (by omega : 0 < B*n+1)) (Nat.cast_le.mpr hb)
    rw [Nat.cast_pow,log_pow,Nat.cast_ofNat] at ht
    have hn₀ := Nat.cast_pos (α := ℝ) |>.mpr hn'
    change binRate B - 2 * (log n / n) ≤ log ((B*n).choose n) / n
    rw [← mul_div_assoc,sub_le_iff_le_add,← add_div,le_div_iff₀ hn₀]
    exact (bin_finite hB hn').2.trans (add_le_add_right ht _)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (bin_finite hB hn).1

/-- An integer whose prime powers fit into 1,...,m loses at most the
excess logarithmic mass of the running lcm over the primorial. -/
theorem radical_bounds {z m : ℕ} (hz : 0 < z) (hd : z ∣ m.lcmUpto) :
    log z + log (primorial m) - log m.lcmUpto ≤ log (∏ p ∈ z.primeFactors, p : ℕ) ∧
    log (∏ p ∈ z.primeFactors, p : ℕ) ≤ log z := by
  let g := Nat.gcd z (primorial m)
  let r := ∏ p ∈ z.primeFactors, p
  have hr : 0 < r := SingleRow.prime_product_pos (fun _ hp => Nat.prime_of_mem_primeFactors hp)
  have hg : g ∣ r := by
    have hs : Squarefree g := (squarefree_primorial m).squarefree_of_dvd
      (Nat.gcd_dvd_right _ _)
    have hh : g.primeFactors ⊆ z.primeFactors := Nat.primeFactors_mono
      (Nat.gcd_dvd_left _ _) hz.ne'
    exact (Nat.prod_primeFactors_of_squarefree hs) ▸
      prod_dvd_prod_of_subset _ _ (fun p => p) hh
  have ha : z * primorial m ∣ r * m.lcmUpto := by
    rw [← Nat.gcd_mul_lcm]
    exact Nat.mul_dvd_mul hg (Nat.lcm_dvd hd (Nat.primorial_dvd_lcmUpto m))
  have hp := primorial_pos m
  have hm := Nat.lcmUpto_pos m
  have he := log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hz hp))
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.mul_pos hr hm) ha))
  rw [Nat.cast_mul,Nat.cast_mul,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at he
  exact ⟨sub_le_iff_le_add.mpr he, log_le_log (Nat.cast_pos.mpr hr)
    (Nat.cast_le.mpr (Nat.le_of_dvd hz (Nat.prod_primeFactors_dvd z)))⟩

/-- The prime number theorem removes the entire repeated-prime contribution
to a divisor of the running lcm, even when the divisor depends on n. -/
theorem radical_limit {z : ℕ → ℕ} {B : ℕ} {L : ℝ} (hB : 0 < B)
    (hz : ∀ n, 0 < z n) (hd : ∀ n, z n ∣ (B*n).lcmUpto)
    (h : Tendsto (fun n => log (z n) / n) atTop (𝓝 L)) :
    Tendsto (fun n => log (∏ p ∈ (z n).primeFactors, p : ℕ) / n) atTop (𝓝 L) := by
  have hp := scale_limit (a := fun n => log (primorial n))
    Nat.tendsto_log_primorial_div_atTop hB
  have hm := scale_limit (a := fun n => log n.lcmUpto)
    Nat.tendsto_log_lcmUpto_div_atTop hB
  have ht := (h.add hp).sub hm
  rw [add_sub_cancel_right] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht h
  · filter_upwards with n
    simpa only [sub_div, add_div] using div_le_div_of_nonneg_right
      (radical_bounds (hz n) (hd n)).1 (Nat.cast_nonneg (α := ℝ) n)
  · filter_upwards with n
    exact div_le_div_of_nonneg_right (radical_bounds (hz n) (hd n)).2 (Nat.cast_nonneg _)

/-- It suffices for the overlap to compute the logarithmic rate of a gcd.
The full prime product, the binomial and the removal of higher powers
have all been handled independently. -/
theorem center_of_gcd {B : ℕ} (hB : 2 ≤ B) (s : ℕ) {J : ℝ}
    (hJ : Tendsto (fun n : ℕ =>
      log (Nat.gcd ((B*n).choose n) n.centralBinom) / n) atTop (𝓝 J)) :
    Tendsto (fun n => log (SingleRow.center s B n)/n) atTop
      (𝓝 ((s:ℝ)*B + binRate B + J)) := by
  have hb : 0 < B := by omega
  have hc (n : ℕ) : 0 < (B*n).choose n := Nat.choose_pos (Nat.le_mul_of_pos_left _ hb)
  have hg (n : ℕ) : 0 < Nat.gcd ((B*n).choose n) n.centralBinom :=
    Nat.gcd_pos_of_pos_left _ (hc n)
  have hr := radical_limit (z := fun n => Nat.gcd ((B*n).choose n) n.centralBinom)
    hb hg (fun n => (Nat.gcd_dvd_left _ _).trans
      (Chebyshev.choose_dvd_lcmUpto (Nat.le_mul_of_pos_left n hb))) hJ
  have hp := scale_limit (a := fun n => log (primorial n))
    Nat.tendsto_log_primorial_div_atTop hb
  rw [mul_one] at hp
  refine (((hp.const_mul (s:ℝ)).add (bin_limit hB)).add hr).congr' ?_
  filter_upwards with n
  have hp' := primorial_pos (B*n)
  have hc' := hc n
  have hr' : 0 < ∏ p ∈ (Nat.gcd ((B*n).choose n) n.centralBinom).primeFactors, p :=
    SingleRow.prime_product_pos (fun _ h => Nat.prime_of_mem_primeFactors h)
  simp only [SingleRow.center, ← primorial_eq_prod_primesLE, Nat.cast_mul, Nat.cast_pow]
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow]
  ring

/-- On B = 2 the overlap is the central binomial coefficient itself.
The full limit of the paper's actual integer W is unconditional. -/
theorem center_two (s : ℕ) :
    Tendsto (fun n => log (SingleRow.center s 2 n)/n) atTop
      (𝓝 (2*(s:ℝ) + 4*log 2)) := by
  have hb : binRate 2 = 2*log 2 := by norm_num [binRate]
  have he := center_of_gcd (by decide : 2 ≤ 2) s (J := binRate 2)
    (by simpa only [← Nat.centralBinom_eq_two_mul_choose,Nat.gcd_self] using
      bin_limit (by decide : 2 ≤ 2))
  rw [hb, Nat.cast_ofNat,show (s:ℝ)*2+2*log 2+2*log 2 = 2*s+4*log 2 by ring] at he
  exact he

end OddZeta.Witness
end

#lint+ docBlameThm
