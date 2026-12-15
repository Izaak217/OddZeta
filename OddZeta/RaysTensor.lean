module

import Batteries.Tactic.Lint
public import OddZeta.RaysFiniteType
public import OddZeta.RaysBumps
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.RaysTensor · v0.3.1

A triangular orbit average with a uniform error in every shift.
-/

@[expose] public section

noncomputable section
namespace OddZeta.GraphSieve

open Filter Finset Curve Topology


open Asym Real


variable {ι : Type} [Fintype ι] {α β : ι → ℝ} {R : ℝ} {H : ℕ}

/-- Product kernel on the multidimensional torus. -/
def tensor (m : ι → ℕ) (H : ℕ) (x : ι → ℝ) : ℝ := ∏ i, bump (m i) H (x i)

/-- The triangular average uses all differences of indices less than N. -/
def average (m : ι → ℕ) (H N : ℕ) (α β : ι → ℝ) : ℝ :=
  ∑ p : Fin N × Fin N, tensor m H (fun i => (diffMode p:ℝ)*α i + β i)

/-- The sum over index differences yields the squared geometric sum. -/
theorem triangular (N : ℕ) (α β : ι → ℝ) (k : ι → ℤ) :
    ∑ p : Fin N × Fin N, wave (freq k (fun i => (diffMode p:ℝ)*α i + β i)) =
      (‖waveSum N (freq k α)‖^2:ℝ) * wave (freq k β) := by
  rw [waveSum_sq,sum_mul]
  apply sum_congr rfl
  intro p _
  rw [← wave_add]
  congr 1
  simp only [freq,mul_add,sum_add_distrib,mul_sum,mul_left_comm (k _:ℝ)]

variable [DecidableEq ι]

/-- Fourier support of the product kernel. -/
def spectrum (m : ι → ℕ) (H : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset (fun i => band (m i*H))

/-- Every frequency lies in the individual band. -/
theorem spectrum_bound {m : ι → ℕ} (hm : ∀ i, m i ≤ 2)
    {k : ι → ℤ} (hk : k ∈ spectrum m H) (i : ι) :
    |(k i:ℝ)| ≤ 2*H := by
  have hb : |k i| ≤ ((m i*H:ℕ):ℤ) :=
    abs_le.mpr (mem_Icc.mp (Fintype.mem_piFinset.mp hk i))
  exact (show |(k i:ℝ)| ≤ ((m i*H:ℕ):ℝ) by exact_mod_cast hb).trans
    (by exact_mod_cast Nat.mul_le_mul_right H (hm i))

/-- Exact finite tensor Fourier expansion. -/
theorem tensor_sum (m : ι → ℕ) (H : ℕ) (x : ι → ℝ) :
    (tensor m H x:ℂ) = ∑ k ∈ spectrum m H,
      (∏ i, kernelCoef (m i) H (k i)) * wave (freq k x) := by
  simp only [tensor,Complex.ofReal_prod,bump_sum]
  rw [prod_univ_sum (fun i => band (m i*H))
    (fun i k => kernelCoef (m i) H k * wave (k*x i))]
  simp only [prod_mul_distrib,spectrum,freq,wave_sum]

/-- Removing the central frequency leaves only squared geometric sums. -/
theorem average_error (m : ι → ℕ) (hH : 0 < H) (N : ℕ) (α β : ι → ℝ) :
    ((average m H N α β - (N:ℝ)^2:ℝ):ℂ) =
      ∑ k ∈ (spectrum m H).erase 0, (∏ i, kernelCoef (m i) H (k i)) *
        ((‖waveSum N (freq k α)‖^2:ℝ) * wave (freq k β)) := by
  have h : (0:ι → ℤ) ∈ spectrum m H := Fintype.mem_piFinset.mpr fun _ => zero_band _
  rw [average, Complex.ofReal_sub,Complex.ofReal_sum]
  simp only [tensor_sum]
  rw [sum_comm]
  simp_rw [← mul_sum, triangular]
  rw [← sum_erase_add _ _ h]
  simp [freq,kernelCoef_zero _ hH,waveSum_zero,wave_zero]

omit [DecidableEq ι] in
/-- All shifts have the same small absolute deviation. No logarithmic loss
is needed for the reciprocal-square sum. -/
theorem average_bound {m : ι → ℕ} (hm : ∀ i, m i ≤ 2)
    (hH : 0 < H) (N : ℕ) (β : ι → ℝ) (hR : 0 < R) (hs : Separated α H R) :
    |average m H N α β - (N:ℝ)^2| ≤ 4*R^2 := by
  classical
  let G := (spectrum m H).erase 0
  have hz (k : ι → ℤ) (hk : k ∈ G) : 1 ≤ R*distZ (freq k α) := by
    apply hs k (mem_erase.mp hk).1
    intro i
    linarith [spectrum_bound hm (mem_erase.mp hk).2 i]
  have hd (k : ι → ℤ) (hk : k ∈ G) (l : ι → ℤ) (hl : l ∈ G) (hkl : k ≠ l) :
      1 ≤ R*distZ (freq k α - freq l α) := by
    rw [← freq_sub]
    apply hs _ (sub_ne_zero.mpr hkl)
    intro i
    rw [Pi.sub_apply,Int.cast_sub]
    apply (abs_sub _ _).trans
    linarith [spectrum_bound hm (mem_erase.mp hk).2 i,spectrum_bound hm (mem_erase.mp hl).2 i]
  rw [← Real.norm_eq_abs,← Complex.norm_real,average_error _ hH]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (square_bound G (fun k => freq k α) hR hz hd)
  apply sum_le_sum
  intro k hk
  have hp : 0 < distZ (freq k α) :=
    pos_of_mul_pos_right (zero_lt_one.trans_le (hz k hk)) hR.le
  rw [norm_mul,norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  refine (mul_le_of_le_one_left (sq_nonneg _) ?_).trans
    (pow_le_pow_left₀ (norm_nonneg _) (waveSum_bound _ hp) 2)
  rw [norm_prod]
  simpa only [prod_const_one] using prod_le_prod₀ (s:=univ)
    (fun i _ => norm_nonneg (kernelCoef (m i) H (k i)))
    (fun i _ => kernelCoef_norm (m i) hH (k i))

end OddZeta.GraphSieve
end

#lint+ docBlameThm
