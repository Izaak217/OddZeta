module

import Batteries.Tactic.Lint
public import OddZeta.Dual
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.Floor.Ring
public import OddZeta.Prescribed
public import OddZeta.Moments
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.GCongr

/-! # OddZeta.Counting · v0.2.0 -/

@[expose] public section

/-! ## Elementary chord and finite geometric sum bounds (§7) -/

namespace OddZeta.Asym

open Finset Real
open scoped ComplexConjugate

/-- Character on integer arguments. -/
theorem wave_int (z : ℤ) : wave z = 1 := by
  rw [wave, ← Complex.exp_int_mul_two_pi_mul_I z]
  congr 1
  push_cast
  ring

/-- Integer translations of the phase have no effect. -/
theorem wave_shift (x : ℝ) (z : ℤ) : wave (x + z) = wave x := by
  rw [wave_add,wave_int,mul_one]

/-- Complex conjugation reverses the wave. -/
theorem wave_neg (x : ℝ) : wave (-x) = conj (wave x) := by
  simp only [wave, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg, Complex.ofReal_neg, neg_mul]

/-- A phase in the centered half-period already realizes the distance to the lattice. -/
theorem distZ_small {x : ℝ} (hx : |x| ≤ 1/2) : distZ x = |x| := by
  refine le_antisymm (by simpa using distZ_le x 0) ?_
  unfold distZ
  by_cases he : round x = 0
  · simp [he]
  have h := int_one_norm he
  rw [Int.norm_eq_abs] at h
  have ht := abs_sub (x:ℝ) (x - (round x:ℤ))
  rw [sub_sub_cancel] at ht
  linarith

/-- A point away from both endpoints of a fundamental period has positive distance. -/
theorem distZ_middle {x δ : ℝ} (hl : δ ≤ x) (hr : x ≤ 1-δ) : δ ≤ distZ x := by
  unfold distZ
  by_cases hz : round x ≤ 0
  · have h : (round x:ℝ) ≤ 0 := by exact_mod_cast hz
    exact le_trans (by linarith) (le_abs_self _)
  · have h : 1 ≤ (round x:ℝ) := by exact_mod_cast (show 1 ≤ round x by omega)
    exact le_trans (by linarith) (neg_le_abs _)

/-- Integral translations preserve the distance. -/
theorem distZ_shift (x : ℝ) (z : ℤ) : distZ (x+z) = distZ x := by
  refine le_antisymm ((distZ_le _ (round x + z)).trans_eq ?_)
    ((distZ_le x (round (x+z) - z)).trans_eq ?_)
  · rw [Int.cast_add,add_sub_add_right_eq_sub]
    rfl
  · rw [Int.cast_sub]
    exact congrArg abs (by ring)

/-- Removing the sign does not alter the distance. -/
theorem distZ_neg (x : ℝ) : distZ (-x) = distZ x := by
  refine le_antisymm ((distZ_le _ (-round x)).trans_eq ?_)
    ((distZ_le x (-round (-x))).trans_eq ?_)
  · rw [Int.cast_neg,neg_sub_neg,abs_sub_comm]
    rfl
  · rw [Int.cast_neg, ← abs_neg, distZ]
    exact congrArg abs (by ring)

/-- Half-angle computation of the complex chord. -/
theorem chord (x : ℝ) : ‖wave x - 1‖ = 2 * |sin (π*x)| := by
  have he : wave (x/2) - wave (-(x/2)) = 2 * (sin (π*x):ℂ) * Complex.I := by
    have h (y : ℝ) : wave (y/2) = (cos (π*y):ℂ) + (sin (π*y):ℂ)*Complex.I := by
      rw [wave,show 2 * π * (y/2) = π*y by ring, Complex.exp_mul_I, Complex.ofReal_sin,
        Complex.ofReal_cos]
    rw [← neg_div, h, h, mul_neg, sin_neg, cos_neg, Complex.ofReal_neg]
    ring
  have hi : wave x - 1 = wave (x/2) * (wave (x/2) - wave (-(x/2))) := by
    rw [mul_sub, ← wave_add, ← wave_add, add_neg_cancel, wave_zero, add_halves]
  rw [hi,he,norm_mul,wave_norm,one_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]

/-- The norm of the chord is bounded below by four times the circle distance. -/
theorem chord_lower (x : ℝ) : 4 * distZ x ≤ ‖wave x - 1‖ := by
  let t := x - (round x:ℤ)
  have ht : distZ x = |t| := rfl
  have hw : wave x = wave t := by
    rw [← wave_shift t (round x),show t + (round x:ℤ) = x by unfold t; ring]
  rw [hw,chord]
  have he := Real.mul_le_sin (mul_nonneg pi_pos.le (distZ_bounds x).1)
    (show π * distZ x ≤ π/2 by
      simpa [div_eq_mul_inv,mul_assoc] using mul_le_mul_of_nonneg_left (distZ_bounds x).2 pi_pos.le)
  rw [show 2 / π * (π * distZ x) = 2 * distZ x by field_simp [pi_pos.ne']] at he
  rw [ht] at he ⊢
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at he ⊢
    linarith [le_abs_self (sin (π*t))]
  · rw [abs_of_nonpos h,mul_neg π,sin_neg] at he
    rw [abs_of_nonpos h]
    linarith [neg_le_abs (sin (π*t))]

/-- Unnormalized geometric character sum. -/
noncomputable def waveSum (N : ℕ) (x : ℝ) : ℂ := ∑ j ∈ range N, wave (j*x)

/-- At the origin every term is one. -/
theorem waveSum_zero (N : ℕ) : waveSum N 0 = N := by simp [waveSum,wave_zero]

/-- Finite geometric series identity. -/
theorem waveSum_mul (N : ℕ) (x : ℝ) :
    waveSum N x * (wave x - 1) = wave (N*x) - 1 := by
  simp only [waveSum,wave_mul,geom_sum_mul]

/-- Size estimate for all nonresonant geometric sums. -/
theorem waveSum_bound (N : ℕ) {x : ℝ} (hx : 0 < distZ x) :
    ‖waveSum N x‖ ≤ (distZ x)⁻¹ := by
  have he := mul_le_mul_of_nonneg_left (chord_lower x) (norm_nonneg (waveSum N x))
  rw [← norm_mul,waveSum_mul] at he
  have ht := norm_sub_le (wave (N*x)) 1
  rw [wave_norm,norm_one] at ht
  rw [← one_div,le_div_iff₀ hx]
  linarith

end OddZeta.Asym

/-! ## Finite Fourier reconstruction on an odd grid (§7) -/

namespace OddZeta.Asym

open Finset

/-- Symmetric frequency interval. -/
def band (H : ℕ) : Finset ℤ := Icc (-(H:ℤ)) H

/-- Number of sample points required to separate this band. -/
def gridLen (H : ℕ) : ℕ := 2*H+1

/-- Positivity of the grid size. -/
theorem gridLen_pos (H : ℕ) : 0 < gridLen H := Nat.succ_pos _

/-- The central frequency belongs to every band. -/
theorem zero_band (H : ℕ) : 0 ∈ band H := by simp [band]

/-- Exact character cancellation on the grid. -/
theorem waveSum_grid {L : ℕ} {k : ℤ} (hk : k ≠ 0) (hb : |k| < L) :
    waveSum L ((k:ℝ)/L) = 0 := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast (abs_nonneg k).trans_lt hb
  have hw : wave ((k:ℝ)/L) ≠ 1 := by
    intro he
    obtain ⟨z,hz⟩ := wave_integer he
    have hd : |(z:ℝ)| < 1 := by
      rw [← hz,abs_div,abs_of_pos hl,div_lt_one hl]
      exact_mod_cast hb
    have hz0 : |z| < 1 := by exact_mod_cast hd
    rw [abs_lt] at hz0
    rw [show z = 0 by omega, Int.cast_zero] at hz
    exact (div_ne_zero (Int.cast_ne_zero.mpr hk) hl.ne') hz
  have ht := waveSum_mul L ((k:ℝ)/L)
  rw [mul_div_cancel₀ _ hl.ne',wave_int,sub_self] at ht
  exact (mul_eq_zero.mp ht).resolve_right (sub_ne_zero.mpr hw)

/-- Discrete Fourier transform, without the averaging factor. -/
noncomputable def sampleCoef (H : ℕ) (f : ℝ → ℂ) (k : ℤ) : ℂ :=
  ∑ j ∈ range (gridLen H), f (j/gridLen H) * wave (-k*(j/gridLen H))

/-- Inverse transform evaluated at any real point. -/
noncomputable def reconstruct (H : ℕ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ k ∈ band H, sampleCoef H f k * wave (k*x) / gridLen H

/-- A single frequency in the band has just one nonzero coefficient. -/
theorem sampleCoef_wave {H : ℕ} {a k : ℤ} (ha : a ∈ band H) (hk : k ∈ band H) :
    sampleCoef H (fun x => wave (a*x)) k = if k = a then (gridLen H:ℂ) else 0 := by
  have he : sampleCoef H (fun x => wave (a*x)) k =
      waveSum (gridLen H) (((a-k:ℤ):ℝ)/gridLen H) := by
    apply sum_congr rfl
    intro j _
    rw [← wave_add,Int.cast_sub]
    congr 1
    ring
  rw [he]
  by_cases h : k = a
  · simp only [h,ite_true,sub_self,Int.cast_zero,zero_div,waveSum_zero]
  · rw [ite_eq_right h]
    apply waveSum_grid (sub_ne_zero.mpr (Ne.symm h))
    rw [band,mem_Icc] at ha hk
    unfold gridLen
    rw [abs_lt]
    omega

/-- Exact evaluation of the reconstruction on one frequency. -/
theorem reconstruct_wave {H : ℕ} {a : ℤ} (ha : a ∈ band H) (x : ℝ) :
    reconstruct H (fun y => wave (a*y)) x = wave (a*x) := by
  rw [reconstruct,sum_eq_single_of_mem a ha]
  · rw [sampleCoef_wave ha ha,ite_eq_left rfl,mul_div_cancel_left₀ _
      (Nat.cast_ne_zero.mpr (gridLen_pos H).ne')]
  · intro k hk hka
    rw [sampleCoef_wave ha hk,ite_eq_right hka,zero_mul,zero_div]

/-- Reconstruction is additive over arbitrary finite sums. -/
theorem reconstruct_sum {γ : Type} (T : Finset γ) (H : ℕ) (f : γ → ℝ → ℂ) (x : ℝ) :
    reconstruct H (fun y => ∑ i ∈ T, f i y) x = ∑ i ∈ T, reconstruct H (f i) x := by
  unfold reconstruct
  rw [sum_comm (s := T)]
  apply sum_congr rfl
  intro k _
  rw [← sum_div, ← sum_mul]
  congr 2
  unfold sampleCoef
  rw [sum_comm (s := T)]
  simp only [sum_mul]

/-- A sum of characters is determined by the finite grid as soon as
its frequencies lie in the band. -/
theorem reconstruct_band {γ : Type} [Fintype γ] (H : ℕ) (f : ℝ → ℂ) (a : γ → ℤ)
    (ha : ∀ i, a i ∈ band H) (he : ∀ y, f y = ∑ i, wave (a i*y)) (x : ℝ) :
    reconstruct H f x = f x := by
  rw [show f = fun y => ∑ i, wave (a i*y) from funext he,
    reconstruct_sum univ H (fun i y => wave (a i*y))]
  exact sum_congr rfl (fun i _ => reconstruct_wave (ha i) x)

/-- The samples of a nonnegative function bound every Fourier coefficient. -/
theorem sampleCoef_norm (H : ℕ) (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) (k : ℤ) :
    ‖sampleCoef H (fun x => f x) k‖ ≤ ∑ j ∈ range (gridLen H), f (j/gridLen H) := by
  refine (norm_sum_le _ _).trans_eq ?_
  apply sum_congr rfl
  intro j _
  rw [norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hf _)]

end OddZeta.Asym

/-! ## A discrete positive kernel with exact Fourier support (§7) -/

namespace OddZeta.Asym

open Finset
open scoped ComplexConjugate

/-- Integer frequencies for one squared geometric sum. -/
def diffMode {N : ℕ} (i : Fin N × Fin N) : ℤ := (i.1.val:ℤ) - i.2.val

/-- The squared absolute value has a double sum expansion. -/
theorem waveSum_sq (N : ℕ) (x : ℝ) :
    ((‖waveSum N x‖^2 : ℝ):ℂ) = ∑ i : Fin N × Fin N, wave (diffMode i*x) := by
  rw [Complex.sq_norm, ← Complex.mul_conj, waveSum, ← Fin.sum_univ_eq_sum_range, map_sum,
    sum_mul_sum, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [← wave_neg, ← wave_add,diffMode]
  push_cast
  congr 1
  ring

/-- The positive polynomial used for finite smoothing. -/
noncomputable def kernelPow (m N : ℕ) (x : ℝ) : ℝ := ‖waveSum N x‖^(2*m)

/-- Its frequencies are sums of m differences. -/
def kernelMode {m N : ℕ} (p : Fin m → Fin N × Fin N) : ℤ := ∑ i, diffMode (p i)

/-- Every such sum lies in the reconstruction band. -/
theorem kernelMode_mem {m N : ℕ} (p : Fin m → Fin N × Fin N) :
    kernelMode p ∈ band (m*N) := by
  rw [kernelMode,band,mem_Icc]
  have he : (∑ _ : Fin m, (N:ℤ)) = (m*N:ℕ) := by simp
  have ht : (∑ _ : Fin m, -(N:ℤ)) = -((m*N:ℕ):ℤ) := by rw [sum_neg_distrib,he]
  rw [← ht,← he]
  constructor
  · apply sum_le_sum
    intro i _
    unfold diffMode
    omega
  · apply sum_le_sum
    intro i _
    unfold diffMode
    omega

/-- Characters convert the sum of the frequencies into a product. -/
theorem wave_sum {ι : Type} [Fintype ι] (f : ι → ℝ) :
    wave (∑ i, f i) = ∏ i, wave (f i) := by
  simp only [wave,mul_sum,Complex.ofReal_sum,sum_mul,Complex.exp_sum]

/-- Explicit character expansion before grouping equal frequencies. -/
theorem kernelPow_sum (m N : ℕ) (x : ℝ) :
    (kernelPow m N x:ℂ) =
      ∑ p : Fin m → Fin N × Fin N, wave (kernelMode p*x) := by
  rw [kernelPow,pow_mul,Complex.ofReal_pow,waveSum_sq]
  calc
    _ = ∏ _ : Fin m, ∑ j : Fin N × Fin N, wave (diffMode j*x) := by simp
    _ = _ := by
      rw [Fintype.prod_sum (fun (_ : Fin m) (j : Fin N × Fin N) => wave (diffMode j*x))]
      simp only [kernelMode, Int.cast_sum, sum_mul, wave_sum]

/-- The continuous polynomial equals its finite Fourier reconstruction. -/
theorem kernelPow_reconstruct (m N : ℕ) (x : ℝ) :
    reconstruct (m*N) (fun y => kernelPow m N y) x = (kernelPow m N x:ℂ) :=
  reconstruct_band _ _ (@kernelMode m N) kernelMode_mem (kernelPow_sum m N) x

/-- Discrete mass before normalization. -/
noncomputable def kernelMass (m N : ℕ) : ℝ :=
  ∑ j ∈ range (gridLen (m*N)), kernelPow m N (j/gridLen (m*N))

/-- The sample at zero already gives the necessary mass. -/
theorem kernelMass_lower (m N : ℕ) : (N:ℝ)^(2*m) ≤ kernelMass m N := by
  have h := single_le_sum (s := range (gridLen (m*N)))
    (f := fun j : ℕ => kernelPow m N (j/gridLen (m*N)))
    (fun _ _ => by unfold kernelPow; positivity) (mem_range.mpr (gridLen_pos _))
  simpa only [Nat.cast_zero,zero_div,kernelMass,kernelPow,waveSum_zero,norm_natCast] using h

/-- Positivity of the mass. -/
theorem kernelMass_pos (m : ℕ) {N : ℕ} (hN : 0 < N) : 0 < kernelMass m N :=
  lt_of_lt_of_le (by positivity) (kernelMass_lower _ _)

/-- The normalized kernel. -/
noncomputable def sampledKernel (m N : ℕ) (x : ℝ) : ℝ :=
  kernelPow m N x / kernelMass m N

/-- Nonnegativity holds at every real argument. -/
theorem sampledKernel_nonneg (m : ℕ) {N : ℕ} (hN : 0 < N) (x : ℝ) :
    0 ≤ sampledKernel m N x :=
  div_nonneg (pow_nonneg (norm_nonneg _) _) (kernelMass_pos m hN).le

/-- Away from the integers the kernel is small to an arbitrary even power. -/
theorem sampledKernel_tail (m : ℕ) {N : ℕ} (hN : 0 < N) {δ x : ℝ}
    (hδ : 0 < δ) (hx : δ ≤ distZ x) :
    sampledKernel m N x ≤ ((N * δ)^(2*m))⁻¹ := by
  have ht : ‖waveSum N x‖ ≤ δ⁻¹ :=
    (waveSum_bound _ (hδ.trans_le hx)).trans ((inv_le_inv₀ (hδ.trans_le hx) hδ).mpr hx)
  calc
    _ ≤ (δ⁻¹)^(2*m) / (N:ℝ)^(2*m) := div_le_div₀ (by positivity)
      (pow_le_pow_left₀ (norm_nonneg _) ht _) (by positivity) (kernelMass_lower m N)
    _ = _ := by rw [inv_pow,mul_pow,mul_inv,div_eq_mul_inv,mul_comm]

end OddZeta.Asym

/-! ## Sample averages and their Fourier coefficients (§7) -/

namespace OddZeta.Asym

open Finset

/-- The sample transform divided by the total mass. -/
noncomputable def kernelCoef (m N : ℕ) (k : ℤ) : ℂ :=
  sampleCoef (m*N) (fun y => kernelPow m N y) k / kernelMass m N

/-- The constant kernel coefficient is exactly one. -/
theorem kernelCoef_zero (m : ℕ) {N : ℕ} (hN : 0 < N) : kernelCoef m N 0 = 1 := by
  have he : sampleCoef (m*N) (fun y => kernelPow m N y) 0 = (kernelMass m N:ℂ) := by
    simp [sampleCoef,kernelMass,wave_zero]
  rw [kernelCoef,he,div_self (Complex.ofReal_ne_zero.mpr (kernelMass_pos m hN).ne')]

/-- No coefficient has norm greater than the central one. -/
theorem kernelCoef_norm (m : ℕ) {N : ℕ} (hN : 0 < N) (k : ℤ) :
    ‖kernelCoef m N k‖ ≤ 1 := by
  rw [kernelCoef,norm_div,Complex.norm_real,Real.norm_of_nonneg (kernelMass_pos _ hN).le,
    div_le_one (kernelMass_pos _ hN)]
  exact sampleCoef_norm _ (kernelPow m N) (fun _ => pow_nonneg (norm_nonneg _) _) _

/-- Expansion of the normalized kernel, with the grid averaging factor. -/
theorem sampledKernel_eq (m N : ℕ) (x : ℝ) :
    (sampledKernel m N x : ℂ) =
      ∑ k ∈ band (m*N), kernelCoef m N k * wave (k*x) / gridLen (m*N) := by
  rw [sampledKernel,Complex.ofReal_div, ← kernelPow_reconstruct,reconstruct,sum_div]
  apply sum_congr rfl
  intro k _
  unfold kernelCoef
  ring

/-- Smooth weight for J consecutive samples starting at a. -/
noncomputable def sampleWindow (m N J : ℕ) (a x : ℝ) : ℝ :=
  ∑ j ∈ range J, sampledKernel m N (x - a - j/gridLen (m*N))

/-- Fourier coefficients of a window, including the average of a geometric progression. -/
noncomputable def windowCoef (m N J : ℕ) (a : ℝ) (k : ℤ) : ℂ :=
  kernelCoef m N k * wave (-k*a) * (waveSum J (-k / gridLen (m*N)) / gridLen (m*N))

/-- A sample window is a finite trigonometric polynomial of the same degree. -/
theorem sampleWindow_eq (m N J : ℕ) (a x : ℝ) :
    (sampleWindow m N J a x:ℂ) =
      ∑ k ∈ band (m*N), windowCoef m N J a k * wave (k*x) := by
  rw [sampleWindow,Complex.ofReal_sum]
  simp only [sampledKernel_eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [windowCoef,waveSum,sum_div,mul_sum,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [show (k:ℝ)*(x-a-j/gridLen (m*N)) = -k*a + j*(-k/gridLen (m*N)) + k*x by ring,
    wave_add,wave_add]
  ring

/-- Central coefficient is the fraction of samples retained. -/
theorem windowCoef_zero (m J : ℕ) {N : ℕ} (hN : 0 < N) (a : ℝ) :
    windowCoef m N J a 0 = ((J / (gridLen (m*N):ℝ):ℝ):ℂ) := by
  simp [windowCoef,kernelCoef_zero _ hN,wave_zero,waveSum_zero]

/-- In-band nonzero grid frequencies are a known positive distance from resonance. -/
theorem band_distance {H : ℕ} {k : ℤ} (hk : k ∈ band H) :
    distZ (-k / gridLen H) = ‖k‖ / (gridLen H:ℝ) := by
  rw [Int.norm_eq_abs]
  have he : |-(k:ℝ) / gridLen H| = |(k:ℝ)| / (gridLen H:ℝ) := by
    rw [abs_div,abs_neg,abs_of_nonneg (Nat.cast_nonneg (gridLen H) : 0 ≤ (gridLen H : ℝ))]
  refine (distZ_small ?_).trans he
  rw [he,div_le_iff₀ (Nat.cast_pos.mpr (gridLen_pos _))]
  have h : |(k:ℝ)| ≤ (H:ℝ) := by exact_mod_cast abs_le.mpr (mem_Icc.mp hk)
  unfold gridLen
  push_cast
  linarith

/-- Central and noncentral modes obey the usual reciprocal coordinate weight. -/
theorem windowCoef_bound (m : ℕ) {N J : ℕ} (hN : 0 < N) (hJ : J ≤ gridLen (m*N))
    (a : ℝ) {k : ℤ} (hk : k ∈ band (m*N)) : ‖windowCoef m N J a k‖ ≤ (max 1 ‖k‖)⁻¹ := by
  have hl : (0:ℝ) < gridLen (m*N) := Nat.cast_pos.mpr (gridLen_pos _)
  by_cases hz : k = 0
  · rw [hz,windowCoef_zero _ _ hN,Complex.norm_real,Real.norm_of_nonneg (by positivity),
      norm_zero,max_eq_left zero_le_one,inv_one,div_le_one hl]
    exact_mod_cast hJ
  · have hpos := norm_pos_iff.mpr hz
    have hh : 0 < distZ (-k / gridLen (m*N)) := by
      rw [band_distance hk]
      exact div_pos hpos hl
    have he := waveSum_bound J hh
    rw [band_distance hk] at he
    rw [windowCoef,norm_mul,norm_mul,wave_norm,mul_one,norm_div,norm_natCast,
      max_eq_right (int_one_norm hz)]
    refine (mul_le_of_le_one_left (by positivity) (kernelCoef_norm _ hN _)).trans ?_
    exact (div_le_div_of_nonneg_right he hl.le).trans_eq (by field_simp)

/-- All samples have total weight one for every real phase. -/
theorem sampleWindow_full (m : ℕ) {N : ℕ} (hN : 0 < N) (a x : ℝ) :
    sampleWindow m N (gridLen (m*N)) a x = 1 := by
  apply Complex.ofReal_injective
  rw [sampleWindow_eq,sum_eq_single_of_mem 0 (zero_band _),windowCoef_zero _ _ hN]
  · simp [div_self (Nat.cast_ne_zero.mpr (gridLen_pos (m*N)).ne' :
      (gridLen (m*N):ℝ) ≠ 0),wave_zero]
  · intro k hk hz
    have he : |(-k:ℤ)| < gridLen (m*N) := by
      have ha := abs_le.mpr (mem_Icc.mp hk)
      rw [abs_neg]
      unfold gridLen
      omega
    have hh := waveSum_grid (neg_ne_zero.mpr hz) he
    rw [Int.cast_neg] at hh
    rw [windowCoef,hh,zero_div,mul_zero,zero_mul]

/-- Truncation to a valid window preserves the unit interval bounds. -/
theorem sampleWindow_bounds (m : ℕ) {N J : ℕ} (hN : 0 < N) (hJ : J ≤ gridLen (m*N))
    (a x : ℝ) : 0 ≤ sampleWindow m N J a x ∧ sampleWindow m N J a x ≤ 1 := by
  refine ⟨sum_nonneg (fun _ _ => sampledKernel_nonneg m hN _),?_⟩
  rw [← sampleWindow_full m hN a x]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hJ)
    (fun _ _ _ => sampledKernel_nonneg _ hN _)

end OddZeta.Asym

/-! ## Cyclic intervals and box counts with arbitrary endpoint conventions (§7) -/

namespace OddZeta.Asym

open Finset

/-- A cyclic interval, specified by an initial point and a length in [0,1].
The endpoints may be included or excluded independently. -/
structure Arc where
  /-- Initial point in the real line. -/
  start : ℝ
  /-- Length measured in turns. -/
  width : ℝ
  /-- Nonnegative length. -/
  nonneg : 0 ≤ width
  /-- Length at most a full period. -/
  le_one : width ≤ 1
  /-- The membership test on real representatives. -/
  contains : ℝ → Prop
  /-- The test descends to the circle. -/
  periodic : ∀ x : ℝ, ∀ z : ℤ, contains (x+z) ↔ contains x
  /-- Every point in the open arc belongs. -/
  inner : ∀ t : ℝ, 0 < t → t < width → ∀ z : ℤ, contains (start+t+z)
  /-- Every point belonging to the arc is in its closure, allowing a jump by an integer. -/
  outer : ∀ x : ℝ, contains x → ∃ t : ℝ, 0 ≤ t ∧ t ≤ width ∧ ∃ z : ℤ, x = start+t+z

/-- Open centered arc, with arbitrary center and any allowed length. -/
noncomputable def centeredArc (θ w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1) : Arc where
  start := θ-w/2
  width := w
  nonneg := hw
  le_one := hw'
  contains := fun x => distZ (x-θ) < w/2
  periodic := by
    intro x z
    rw [add_sub_right_comm,distZ_shift]
  inner := by
    intro t ht hu z
    rw [add_sub_right_comm,distZ_shift]
    refine lt_of_le_of_lt (distZ_le _ 0) ?_
    rw [Int.cast_zero,sub_zero]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  outer := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hx
    refine ⟨x-θ-(round (x-θ):ℤ)+w/2,by linarith,by linarith,round (x-θ),?_⟩
    ring

/-- Ordinary open interval in a fixed fundamental domain. -/
noncomputable def fractArc (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : Arc where
  start := a
  width := b-a
  nonneg := sub_nonneg.mpr hab
  le_one := by linarith
  contains := fun x => a < Int.fract x ∧ Int.fract x < b
  periodic := by
    intro x z
    rw [Int.fract_add_intCast]
  inner := by
    intro t ht hu z
    rw [Int.fract_add_intCast,Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    constructor <;> linarith
  outer := by
    rintro x ⟨hx,hx'⟩
    refine ⟨Int.fract x-a,by linarith,by linarith,⌊x⌋,?_⟩
    rw [Int.fract]
    ring

variable {ι : Type}

/-- Membership in all coordinate intervals. -/
def inBox (I : ι → Arc) (x : ι → ℝ) : Prop := ∀ i, (I i).contains (x i)

variable [Fintype ι]

/-- Volume of the box, with no endpoint correction. -/
noncomputable def boxVol (I : ι → Arc) : ℝ := ∏ i, (I i).width

/-- The volume is a number between zero and one. -/
theorem boxVol_bounds (I : ι → Arc) : 0 ≤ boxVol I ∧ boxVol I ≤ 1 :=
  ⟨prod_nonneg (fun i _ => (I i).nonneg),
    prod_le_one₀ (fun i _ => (I i).nonneg) (fun i _ => (I i).le_one)⟩

omit [Fintype ι] in
/-- Number of rows in an arbitrary finite block meeting the box. -/
noncomputable def boxCount (T : Finset ℕ) (u : ℕ → ι → ℝ) (I : ι → Arc) : ℕ := by
  classical
  exact (T.filter fun n => inBox I (u n)).card

omit [Fintype ι] in
/-- Positivity of the count gives a row and all membership witnesses. -/
theorem boxCount_pos {T : Finset ℕ} {u : ℕ → ι → ℝ} {I : ι → Arc}
    (h : 0 < boxCount T u I) : ∃ n ∈ T, inBox I (u n) := by
  classical
  obtain ⟨n,hn⟩ := card_pos.mp h
  exact ⟨n,mem_filter.mp hn⟩

end OddZeta.Asym

/-! ## Statements for arithmetic progressions and dyadic minima (§7) -/

namespace OddZeta.Asym

open Curve Filter Finset

variable {ι : Type} [Fintype ι]

/-- Absolute counting error on every supported progression, uniformly
over real endpoints, integer residue classes and boxes. -/
def Discrepancy (S : Finset Nat.Primes) (u : ℕ → ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
    ∀ D : ℕ, sPart S D = D → (D:ℝ) ≤ X → ∀ a : ℤ, ∀ I : ι → Arc,
    |(boxCount (block X D a) u I:ℝ) - X/D * boxVol I| ≤ C * X^ε

/-- The product minimum is (D/X) times a subpower factor.
We state both uniform bounds using an actual witness for the upper bound. -/
def ProductMin (S : Finset Nat.Primes) (u : ℕ → ι → ℝ) (θ : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    ∀ D : ℕ, sPart S D = D → (D:ℝ) ≤ X →
    (∀ n ∈ block X D 0, (D/X) * X^(-ε) ≤ ∏ i, distZ (u n i - θ i)) ∧
    (∃ n ∈ block X D 0, (∏ i, distZ (u n i - θ i)) ≤ (D/X) * X^ε)

/-- The minimum of the largest distance, expressed by matching pointwise
and existential estimates at every positive exponent loss. -/
def MaxMin (S : Finset Nat.Primes) (u : ℕ → ι → ℝ) (θ : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    ∀ D : ℕ, sPart S D = D → (D:ℝ) ≤ X →
    (∀ n ∈ block X D 0, ∃ i, (D/X)^(1 / (Fintype.card ι:ℝ)) * X^(-ε) ≤ distZ (u n i - θ i)) ∧
    (∃ n ∈ block X D 0, ∀ i, distZ (u n i - θ i) ≤ (D/X)^(1 / (Fintype.card ι:ℝ)) * X^ε)

/-- Exact pointwise lower estimate as obtained from §6. -/
def ProductLower (S : Finset Nat.Primes) (u : ℕ → ι → ℝ) (θ : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (n:ℝ)^(-ε) / ((n:ℝ) / sPart S n) < ∏ i, distZ (u n i - θ i)

end OddZeta.Asym

/-! ## Upper and lower discrete approximations to a cyclic interval (§7) -/

namespace OddZeta.Asym

open Finset

/-- Number of consecutive grid points in the enlarged arc. -/
noncomputable def upperLength (I : Arc) (δ : ℝ) (L : ℕ) : ℕ :=
  min L ⌈(I.width + 4*δ) * L⌉₊

/-- Number of consecutive grid points in the contracted arc. -/
noncomputable def lowerLength (I : Arc) (δ : ℝ) (L : ℕ) : ℕ :=
  ⌊(I.width - 4*δ) * L⌋₊

/-- Either choice gives a grid segment no longer than the full grid. -/
theorem lengths_bound (I : Arc) {δ : ℝ} (hδ : 0 ≤ δ) (L : ℕ) :
    upperLength I δ L ≤ L ∧ lowerLength I δ L ≤ L := by
  refine ⟨min_le_left _ _,?_⟩
  have he : (I.width - 4*δ) * L ≤ (L:ℝ) :=
    mul_le_of_le_one_left (Nat.cast_nonneg _) (by linarith [I.le_one])
  exact (Nat.floor_mono he).trans_eq (Nat.floor_natCast _)

/-- The volume penalty for enlarging the interval. -/
theorem upperLength_vol (I : Arc) {δ : ℝ} (hδ : 0 ≤ δ) {L : ℕ} (hL : 0 < L) :
    (upperLength I δ L:ℝ) / L ≤ I.width + (4*δ + 1/L) := by
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have he := Nat.ceil_lt_add_one (mul_nonneg
    (add_nonneg I.nonneg (by positivity : 0 ≤ 4*δ)) (Nat.cast_nonneg L))
  have ht := Nat.cast_le (α := ℝ) |>.mpr
    (show upperLength I δ L ≤ ⌈(I.width + 4*δ) * L⌉₊ from min_le_right _ _)
  rw [div_le_iff₀ hl]
  field_simp
  linarith

/-- The volume penalty for contracting the interval. -/
theorem lowerLength_vol (I : Arc) (δ : ℝ) {L : ℕ} (hL : 0 < L) :
    I.width ≤ (lowerLength I δ L:ℝ) / L + (4*δ + 1/L) := by
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have he := Nat.lt_floor_add_one ((I.width - 4*δ)*L)
  unfold lowerLength
  field_simp
  linarith

/-- At an accepted point the omitted samples of the enlarged arc are
all far from the unperturbed phase. -/
theorem upper_margin (I : Arc) {δ x y : ℝ} (hxy : |x-y| ≤ δ) (hy : I.contains y)
    {L j : ℕ} (hj : j ∈ Ico (upperLength I δ L) L) :
    δ ≤ distZ (x - (I.start-2*δ) - j/L) := by
  obtain ⟨hj,hjl⟩ := mem_Ico.mp hj
  have hl : (0:ℝ) < L := Nat.cast_pos.mpr (Nat.zero_le j |>.trans_lt hjl)
  have ht : I.width+4*δ ≤ (j:ℝ)/L := by
    rw [le_div_iff₀ hl]
    exact Nat.ceil_le.mp ((min_le_iff.mp hj).resolve_left (not_le_of_gt hjl))
  have hu : (j:ℝ)/L < 1 := (div_lt_one hl).mpr (Nat.cast_lt.mpr hjl)
  obtain ⟨t,ht₁,ht₂,z,hz⟩ := I.outer y hy
  let p := round (x - (I.start-2*δ) - j/L)
  obtain ⟨h₁,h₂⟩ := abs_le.mp hxy
  unfold distZ
  by_cases hp : z ≤ p
  · have hp' : (z:ℝ) ≤ p := Int.cast_le.mpr hp
    exact le_trans (by unfold p at hp'; linarith) (neg_le_abs _)
  · have hp' : (p:ℝ)+1 ≤ z := by exact_mod_cast (show p+1 ≤ z by omega)
    exact le_trans (by unfold p at hp'; linarith) (le_abs_self _)

/-- At a rejected point all retained samples of the contracted arc are
far from the unperturbed phase. -/
theorem lower_margin (I : Arc) {δ x y : ℝ} (hxy : |x-y| ≤ δ) (hy : ¬I.contains y)
    {L j : ℕ} (hL : 0 < L) (hj : j ∈ range (lowerLength I δ L)) :
    δ ≤ distZ (x - (I.start+2*δ) - j/L) := by
  let p := round (x - (I.start+2*δ) - j/L)
  obtain ⟨h₁,h₂⟩ := abs_le.mp hxy
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have ht : (j:ℝ)/L < I.width-4*δ := by
    rw [div_lt_iff₀ hl]
    have he : 1 ≤ (I.width-4*δ)*L := Nat.floor_pos.mp (Nat.zero_le j |>.trans_lt (mem_range.mp hj))
    exact (Nat.cast_lt.mpr (mem_range.mp hj)).trans_le
      (Nat.floor_le (zero_le_one.trans he))
  have h₀ : 0 ≤ (j:ℝ)/L := by positivity
  by_contra! he
  obtain ⟨h₃,h₄⟩ := abs_lt.mp he
  apply hy
  have ht' : 0 < y-I.start-(p:ℝ) := by unfold p; linarith
  have hu' : y-I.start-(p:ℝ) < I.width := by unfold p; linarith
  convert I.inner _ ht' hu' p using 1
  ring

/-- Worst possible total contribution of all remote grid points. -/
noncomputable def leakage (m N : ℕ) (δ : ℝ) : ℝ :=
  gridLen (m*N) * ((N * δ)^(2*m))⁻¹

/-- The full mass of distant samples, weighted by the positive kernel. -/
theorem leakage_bound (m : ℕ) {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ)
    (a x : ℝ) (G : Finset ℕ) (hG : G ⊆ range (gridLen (m*N)))
    (h : ∀ j ∈ G, δ ≤ distZ (x-a-j/gridLen (m*N))) :
    ∑ j ∈ G, sampledKernel m N (x-a-j/gridLen (m*N)) ≤ leakage m N δ := by
  have he : G.card ≤ gridLen (m*N) := (card_le_card hG).trans_eq (card_range _)
  refine (sum_le_card_nsmul G _ (((N:ℝ)*δ)^(2*m))⁻¹
    (fun j hj => sampledKernel_tail m hN hδ (h j hj))).trans ?_
  rw [nsmul_eq_mul,leakage]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (by positivity)

/-- A point inside the arc receives almost full weight. -/
theorem sampleWindow_upper (m : ℕ) {N : ℕ} (hN : 0 < N) (I : Arc)
    {δ x y : ℝ} (hδ : 0 < δ) (hxy : |x-y| ≤ δ) (hy : I.contains y) :
    1 ≤ sampleWindow m N (upperLength I δ (gridLen (m*N))) (I.start-2*δ) x +
      leakage m N δ := by
  let L := gridLen (m*N)
  let J := upperLength I δ L
  have he := leakage_bound m hN hδ (I.start-2*δ) x (Ico J L)
    (fun _ hj => mem_range.mpr (mem_Ico.mp hj).2) (fun _ hj => upper_margin I hxy hy hj)
  refine le_trans ?_ (add_le_add le_rfl he)
  rw [sampleWindow,sum_range_add_sum_Ico _ (lengths_bound I hδ.le _).1]
  exact (sampleWindow_full m hN _ _).symm.le

/-- A point outside the arc receives at most the leakage weight. -/
theorem sampleWindow_lower (m : ℕ) {N : ℕ} (hN : 0 < N) (I : Arc)
    {δ x y : ℝ} (hδ : 0 < δ) (hxy : |x-y| ≤ δ) (hy : ¬I.contains y) :
    sampleWindow m N (lowerLength I δ (gridLen (m*N))) (I.start+2*δ) x ≤
      leakage m N δ :=
  leakage_bound m hN hδ _ _ _ (range_mono (lengths_bound I hδ.le _).2)
    (fun _ hj => lower_margin I hxy hy (gridLen_pos _) hj)

end OddZeta.Asym

/-! ## Tensor product windows and controlled perturbations (§7) -/

namespace OddZeta.Asym

open Finset

variable {ι : Type}

/-- A one-sided coordinate error in the unit cube accumulates at most linearly. -/
theorem prod_error (T : Finset ι) (a b : ι → ℝ) {e : ℝ} (he : 0 ≤ e)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1)
    (h : ∀ i, a i ≤ b i + e) :
    (∏ i ∈ T, a i) ≤ (∏ i ∈ T, b i) + T.card*e := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    have hp := prod_nonneg (s := T) (f := a) (fun j _ => (ha j).1)
    have ht := prod_le_one₀ (s := T) (f := a) (fun j _ => (ha j).1) (fun j _ => (ha j).2)
    have h₁ := mul_le_mul_of_nonneg_right (h i) hp
    have h₂ := mul_le_mul_of_nonneg_left ih (hb i).1
    have h₃ := mul_le_of_le_one_right he ht
    have h₄ := mul_le_of_le_one_left (by positivity : 0 ≤ (T.card:ℝ)*e) (hb i).2
    linarith

variable [Fintype ι]

/-- The sharp indicator is the product of coordinate indicators. -/
theorem boxCount_sum (T : Finset ℕ) (u : ℕ → ι → ℝ) (I : ι → Arc) [∀ n i, Decidable ((I i).contains (u n i))] :
    (boxCount T u I:ℝ) =
      ∑ n ∈ T, ∏ i, (if (I i).contains (u n i) then (1:ℝ) else 0) := by
  classical
  rw [boxCount, ← sum_boole]
  apply sum_congr rfl
  intro n _
  by_cases hn : inBox I (u n)
  · simp [hn,show ∀ i, (I i).contains (u n i) from hn]
  · obtain ⟨i,hi⟩ := not_forall.mp hn
    rw [ite_eq_right hn,prod_eq_zero (mem_univ i) (ite_eq_right hi)]

/-- Product of the one-dimensional smooth weights. -/
noncomputable def score (m N : ℕ) (J : ι → ℕ) (a x : ι → ℝ) : ℝ :=
  ∏ i, sampleWindow m N (J i) (a i) (x i)

/-- The constant Fourier term of the tensor product. -/
noncomputable def scoreVol (m N : ℕ) (J : ι → ℕ) : ℝ :=
  ∏ i, (J i : ℝ)/gridLen (m*N)

/-- Each normalized grid length belongs to the closed unit interval. -/
theorem gridLength_bounds {m N J : ℕ} (h : J ≤ gridLen (m*N)) :
    0 ≤ (J:ℝ)/gridLen (m*N) ∧ (J:ℝ)/gridLen (m*N) ≤ 1 :=
  ⟨by positivity,(div_le_one (Nat.cast_pos.mpr (gridLen_pos _))).mpr (Nat.cast_le.mpr h)⟩

/-- A uniform error estimate for all smooth tensor products. -/
def SmoothEstimate (m N : ℕ) (T : Finset ℕ) (x : ℕ → ι → ℝ) (E : ℝ) : Prop :=
  ∀ J : ι → ℕ, (∀ i, J i ≤ gridLen (m*N)) → ∀ a : ι → ℝ,
    |(∑ n ∈ T, score m N J a (x n)) - T.card * scoreVol m N J| ≤ E

/-- Transfer the smooth estimate to all box counts with a coordinatewise error δ.
This also covers wrapping intervals and endpoint conventions. -/
theorem smooth_to_sharp {m N : ℕ} (hN : 0 < N) (T : Finset ℕ) (u x : ℕ → ι → ℝ)
    {δ E : ℝ} (hδ : 0 < δ) (hu : ∀ n ∈ T, ∀ i, |x n i - u n i| ≤ δ)
    (hs : SmoothEstimate m N T x E) (I : ι → Arc) :
    |(boxCount T u I:ℝ) - T.card * boxVol I| ≤ E +
      T.card * Fintype.card ι * (leakage m N δ + (4*δ + 1/gridLen (m*N))) := by
  classical
  let L := gridLen (m*N)
  let U := fun i => upperLength (I i) δ L
  let V := fun i => lowerLength (I i) δ L
  let A := fun i => (I i).start - 2*δ
  let B := fun i => (I i).start + 2*δ
  let f := fun n i => if (I i).contains (u n i) then (1:ℝ) else 0
  have hf (n : ℕ) (i : ι) : 0 ≤ f n i ∧ f n i ≤ 1 := by
    unfold f
    split <;> simp
  have hU (i : ι) : U i ≤ gridLen (m*N) := (lengths_bound _ hδ.le _).1
  have hV (i : ι) : V i ≤ gridLen (m*N) := (lengths_bound _ hδ.le _).2
  have hℓ : 0 ≤ leakage m N δ := by unfold leakage; positivity
  have hp : 0 ≤ 4*δ + 1/(gridLen (m*N):ℝ) := by positivity
  have hvolU : scoreVol m N U ≤ boxVol I + Fintype.card ι * (4*δ + 1/gridLen (m*N)) := by
    rw [← card_univ]
    exact prod_error univ _ _ hp (fun i => gridLength_bounds (hU i))
      (fun i => ⟨(I i).nonneg,(I i).le_one⟩) (fun i => upperLength_vol _ hδ.le (gridLen_pos _))
  have hvolV : boxVol I ≤ scoreVol m N V + Fintype.card ι * (4*δ + 1/gridLen (m*N)) := by
    rw [← card_univ]
    exact prod_error univ _ _ hp (fun i => ⟨(I i).nonneg,(I i).le_one⟩)
      (fun i => gridLength_bounds (hV i)) (fun i => lowerLength_vol _ _ (gridLen_pos _))
  have h₁ (n : ℕ) (hn : n ∈ T) :
      (∏ i, f n i) ≤ score m N U A (x n) + Fintype.card ι * leakage m N δ := by
    rw [← card_univ]
    apply prod_error univ _ _ hℓ (hf n)
      (fun i => sampleWindow_bounds m hN (hU i) (A i) (x n i))
    intro i
    unfold f
    split
    · exact sampleWindow_upper _ hN _ hδ (hu n hn i) (by assumption)
    · exact add_nonneg (sampleWindow_bounds m hN (hU i) _ _).1 hℓ
  have h₂ (n : ℕ) (hn : n ∈ T) :
      score m N V B (x n) ≤ (∏ i, f n i) + Fintype.card ι * leakage m N δ := by
    rw [← card_univ]
    apply prod_error univ _ _ hℓ (fun i => sampleWindow_bounds m hN (hV i) (B i) (x n i)) (hf n)
    intro i
    unfold f
    split
    · exact (sampleWindow_bounds m hN (hV i) _ _).2.trans (le_add_of_nonneg_right hℓ)
    · rw [zero_add]
      exact sampleWindow_lower _ hN _ hδ (hu n hn i) (by assumption)
  have h₃ := sum_le_sum h₁
  have h₄ := sum_le_sum h₂
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h₃ h₄
  rw [boxCount_sum,abs_le]
  change -_ ≤ (∑ n ∈ T, ∏ i, f n i) - _ ∧ (∑ n ∈ T, ∏ i, f n i) - _ ≤ _
  constructor
  · linarith only [h₄,(abs_le.mp (hs V hV B)).1,
      mul_le_mul_of_nonneg_left hvolV (Nat.cast_nonneg T.card)]
  · linarith only [h₃,(abs_le.mp (hs U hU A)).2,
      mul_le_mul_of_nonneg_left hvolU (Nat.cast_nonneg T.card)]

end OddZeta.Asym

/-! ## Finite Fourier sum for a box on a progression (§7) -/

namespace OddZeta.Asym

open Finset Curve

variable {ι : Type} [Fintype ι]

/-- Product Fourier coefficient of a tensor window. -/
noncomputable def scoreCoef (m N : ℕ) (J : ι → ℕ) (a : ι → ℝ) (h : ι → ℤ) : ℂ :=
  ∏ i, windowCoef m N (J i) (a i) (h i)

/-- The zero-mode volume. -/
theorem scoreCoef_zero (m : ℕ) {N : ℕ} (hN : 0 < N) (J : ι → ℕ) (a : ι → ℝ) :
    scoreCoef m N J a 0 = (scoreVol m N J:ℂ) := by
  simp only [scoreCoef,Pi.zero_apply,windowCoef_zero _ _ hN,scoreVol,Complex.ofReal_prod]

/-- Affine progression phases give geometric character sums. -/
theorem affine_wave_sum (D M n₀ : ℕ) (h : ι → ℤ) (α b : ι → ℝ) :
    ∑ j ∈ range M, wave (freq h (fun i => α i*(n₀+D*j:ℕ)+b i)) =
      wave (freq h (fun i => α i*n₀+b i)) * waveSum M (D * freq h α) := by
  rw [waveSum,mul_sum]
  refine sum_congr rfl ?_
  intro j _
  rw [← wave_add]
  congr 1
  simp only [freq,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  push_cast
  ring

/-- A progression with any initial index obeys the same character bound. -/
theorem affine_wave_bound (T : Finset ℕ) {D : ℕ} (hD : 0 < D)
    (hT : ∃ n₀ : ℕ, T = (range T.card).image (fun j => n₀ + D*j))
    (h : ι → ℤ) (α b : ι → ℝ) (hp : 0 < distZ (D * freq h α)) :
    ‖∑ n ∈ T, wave (freq h (fun i => α i*n+b i))‖ ≤ (distZ (D * freq h α))⁻¹ := by
  obtain ⟨n₀,ht⟩ := hT
  have hi : Function.Injective (fun j : ℕ => n₀ + D*j) :=
    fun _ _ he => Nat.eq_of_mul_eq_mul_left hD (Nat.add_left_cancel he)
  rw [ht,sum_image hi.injOn,affine_wave_sum,norm_mul,wave_norm,one_mul]
  exact waveSum_bound _ hp

variable [DecidableEq ι]

/-- Full rectangular Fourier support. -/
def modes (ι : Type) [Fintype ι] [DecidableEq ι] (H : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset (fun _ => band H)

/-- The zero vector is always present. -/
theorem zero_modes (H : ℕ) : 0 ∈ modes ι H :=
  Fintype.mem_piFinset.mpr (fun _ => zero_band H)

/-- Every Fourier mode is in the truncated frequency range. -/
theorem modes_bound {H : ℕ} {h : ι → ℤ} (hh : h ∈ modes ι H) : ‖h‖ ≤ H := by
  apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg H)).mpr
  intro i
  have he : |h i| ≤ H := abs_le.mpr (mem_Icc.mp (Fintype.mem_piFinset.mp hh i))
  rw [Int.norm_eq_abs]
  exact_mod_cast he

/-- The tensor coefficient has precisely the required product bound. -/
theorem scoreCoef_bound (m : ℕ) {N : ℕ} (hN : 0 < N) {J : ι → ℕ}
    (hJ : ∀ i, J i ≤ gridLen (m*N)) (a : ι → ℝ)
    {h : ι → ℤ} (hh : h ∈ modes ι (m*N)) : ‖scoreCoef m N J a h‖ ≤ (freqWeight h)⁻¹ := by
  rw [scoreCoef,norm_prod,freqWeight,← prod_inv_distrib]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => windowCoef_bound m hN (hJ i) _ (Fintype.mem_piFinset.mp hh i))

/-- Exact multivariate character expansion by finite distributivity. -/
theorem score_sum (m N : ℕ) (J : ι → ℕ) (a x : ι → ℝ) :
    (score m N J a x:ℂ) = ∑ h ∈ modes ι (m*N), scoreCoef m N J a h * wave (freq h x) := by
  simp only [score,Complex.ofReal_prod,sampleWindow_eq]
  rw [prod_univ_sum (fun _ : ι => band (m*N))
    (fun i k => windowCoef m N (J i) (a i) k * wave (k*x i))]
  simp only [prod_mul_distrib,modes,scoreCoef,freq,wave_sum]

/-- Remove the zero mode exactly and interchange the remaining finite sums. -/
theorem score_difference (m : ℕ) {N : ℕ} (hN : 0 < N) (J : ι → ℕ)
    (a : ι → ℝ) (T : Finset ℕ) (x : ℕ → ι → ℝ) :
    (((∑ n ∈ T, score m N J a (x n)) - T.card * scoreVol m N J : ℝ):ℂ) =
      ∑ h ∈ (modes ι (m*N)).erase 0, scoreCoef m N J a h *
        ∑ n ∈ T, wave (freq h (x n)) := by
  rw [Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast]
  simp only [score_sum]
  rw [sum_comm,← sum_erase_add _ _ (zero_modes (ι := ι) (m*N)),scoreCoef_zero _ hN]
  simp only [show ∀ y : ι → ℝ, freq 0 y = 0 by simp [freq],wave_zero,mul_one,
    sum_const,nsmul_eq_mul,add_sub_cancel_right,mul_sum]

/-- Collect nonzero modes into the weighted reciprocal sum already estimated from (C). -/
theorem smooth_by_sum (m : ℕ) {N : ℕ} (hN : 0 < N) (T : Finset ℕ) {D : ℕ} (hD : 0 < D)
    (hT : ∃ n₀ : ℕ, T = (range T.card).image (fun j => n₀ + D*j))
    (α b : ι → ℝ) (hp : ∀ h : ι → ℤ, h ≠ 0 → 0 < distZ (D * freq h α)) :
    SmoothEstimate m N T (fun n i => α i*n+b i)
      (∑ h ∈ (modes ι (m*N)).erase 0, (freqWeight h * distZ (D * freq h α))⁻¹) := by
  intro J hJ a
  rw [← Real.norm_eq_abs,← Complex.norm_real,score_difference _ hN]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro h hh
  obtain ⟨hne,hm⟩ := mem_erase.mp hh
  rw [norm_mul,mul_inv]
  exact mul_le_mul (scoreCoef_bound m hN hJ a hm) (affine_wave_bound T hD hT h α b (hp h hne))
    (norm_nonneg _) (inv_nonneg.mpr (zero_le_one.trans (freqWeight_one _)))

omit [DecidableEq ι] in
/-- Independence excludes every nonzero frequency resonance. -/
theorem phase_dist_pos {α : ι → ℝ} (hα : LinearIndependent ℚ (fun i : Option ι => i.elim 1 α))
    {D : ℕ} (hD : 0 < D) {h : ι → ℤ} (hh : h ≠ 0) : 0 < distZ (D * freq h α) := by
  rw [← dualVector_freq]
  refine abs_pos.mpr ?_
  intro hz
  have hv : dualVector D h α = 0 := by
    have he := Fintype.linearIndependent_iff.mp hα
      (fun i => (dualVector D h α i:ℚ))
    simp only [Rat.smul_def,Rat.cast_intCast] at he
    ext i
    exact Int.cast_eq_zero.mp (he hz i)
  exact dualVector_ne hD hh α hv

/-- Uniform estimate for smooth windows on every supported progression. -/
theorem smooth_power (H : CoordinateSubspace) (S : Finset Nat.Primes) {α : ι → ℝ}
    (hF : ∀ i, (α i:ℂ) ∈ curvePeriodField)
    (hα : LinearIndependent ℚ (fun i : Option ι => i.elim 1 α)) (b : ι → ℝ)
    {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 0 < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ N D : ℕ, D ≤ N → sPart S D = D →
      ∀ T : Finset ℕ, (∃ n₀ : ℕ, T = (range T.card).image (fun j => n₀ + D*j)) →
      SmoothEstimate m N T (fun n i => α i*n+b i) (C*(N:ℝ)^ε) := by
  obtain ⟨C,hC,he⟩ := reciprocal_power H S hF hα hε
  refine ⟨C*(m:ℝ)^ε,by positivity,?_⟩
  intro N D hd hD T hT J hJ a
  have hp : 0 < D := hD ▸ sPart_pos S D
  have hn : 0 < N := hp.trans_le hd
  have hu := smooth_by_sum m hn T hp hT α b (fun _ hh => phase_dist_pos hα hp hh)
  refine (hu J hJ a).trans ?_
  have hnd := hd.trans (Nat.le_mul_of_pos_left N hm)
  rw [mul_assoc,← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),← Nat.cast_mul]
  exact he _ _ hnd hD _ (fun _ hh => (mem_erase.mp hh).1)
    (fun _ hh => modes_bound (mem_erase.mp hh).2)

end OddZeta.Asym

/-! ## Uniform discrepancy on all supported arithmetic progressions (§7) -/

namespace OddZeta.Asym

open Filter Curve Finset Asymptotics

/-- Choose a polynomial kernel power large enough for a prescribed loss. -/
theorem choose_order {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ 2 ≤ ε * (2*m:ℕ) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
  have hp : (0:ℝ) < m := lt_trans (by positivity) hm
  refine ⟨m,Nat.cast_pos.mp hp,?_⟩
  push_cast
  linarith [(div_lt_iff₀ hε).mp hm]

/-- Discrete leakage with a window width N to the power ε−1. -/
theorem leakage_power {m N : ℕ} (hN : 0 < N) {ε : ℝ}
    (hm : 2 ≤ ε * (2*m:ℕ)) :
    leakage m N ((N:ℝ)^ε / N) ≤ (2*(m:ℝ)+1) / N := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hp := zero_lt_one.trans_le hn
  have hv := Real.rpow_le_rpow_of_exponent_le hn hm
  rw [Real.rpow_two, Real.rpow_mul_natCast hp.le] at hv
  have hl : (gridLen (m*N):ℝ) ≤ (2*(m:ℝ)+1)*N := by
    unfold gridLen
    push_cast
    linarith
  rw [leakage,mul_div_cancel₀ _ hp.ne',← div_eq_mul_inv]
  exact (div_le_div₀ (by positivity) hl (by positivity) hv).trans_eq (by field_simp)

/-- Error charged for replacing smooth boxes by sharp ones. -/
theorem smoothing_cost {m N : ℕ} (hN : 0 < N) (hm : 0 < m) {ε : ℝ}
    (hε : 0 < ε) (he : 2 ≤ ε * (2*m:ℕ)) {M : ℕ} (hM : (M:ℝ) ≤ 4*N) (d : ℕ) :
    (M:ℝ) * d * (leakage m N ((N:ℝ)^ε / N) +
      (4*((N:ℝ)^ε/N) + 1/gridLen (m*N))) ≤ 4*d*(2*(m:ℝ)+6)*(N:ℝ)^ε := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hp := zero_lt_one.trans_le hn
  have hu := Real.one_le_rpow hn hε.le
  have hl : (N:ℝ) ≤ gridLen (m*N) := by
    have ht : N ≤ m*N := Nat.le_mul_of_pos_left N hm
    exact_mod_cast (show N ≤ gridLen (m*N) by unfold gridLen; omega)
  have hi : 1/(gridLen (m*N):ℝ) ≤ 1/(N:ℝ) := one_div_le_one_div_of_le hp hl
  have hc : leakage m N ((N:ℝ)^ε / N) + (4*((N:ℝ)^ε/N) + 1/gridLen (m*N)) ≤
      (2*(m:ℝ)+6) * (N:ℝ)^ε / N := by
    refine (add_le_add (leakage_power hN he) (add_le_add le_rfl hi)).trans ?_
    field_simp
    nlinarith
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg d)) hc
    (by unfold leakage; positivity) (by positivity)).trans_eq (by field_simp)

variable {ι : Type} [Fintype ι]

/-- Inverse-linear displacement is eventually no larger than the smoothing width,
simultaneously on all later rows. -/
theorem displacement {α b : ι → ℝ} {u : ℕ → ι → ℝ}
    (hu : ∀ i, Err 1 (fun n => u n i - (α i*n+b i))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ i, ∀ n : ℕ, N ≤ n → |α i*n+b i - u n i| ≤ (N:ℝ)^ε / N := by
  apply eventually_all.mpr
  intro i
  obtain ⟨c,hc,he⟩ := IsBigO.exists_pos (hu i)
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp he.bound
  have ht : Tendsto (fun N : ℕ => (N:ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop n₀,eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop c)]
    with N hN hN' hv
  intro n hn
  have hb := hn₀ n (hN.trans hn)
  simp only [Real.norm_eq_abs,pow_one,eps,
    abs_of_nonneg (by positivity : 0 ≤ 1/(n:ℝ)),mul_one_div] at hb
  rw [abs_sub_comm]
  exact hb.trans (div_le_div₀ (by positivity) hv (by positivity) (by exact_mod_cast hn))

/-- Count of the block is at most four times the integer cutoff. -/
theorem block_size {X : ℝ} {D : ℕ} (hD : 0 < D) (hd : (D:ℝ) ≤ X) (a : ℤ) :
    ((block X D a).card:ℝ) ≤ 4 * ⌊X⌋₊ := by
  have hp : 1 ≤ (D:ℝ) := by exact_mod_cast hD
  have hx := hp.trans hd
  have hf : (1:ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast (Nat.floor_pos.mpr hx)
  have ht := div_le_self (zero_le_one.trans hx) hp
  linarith [(abs_le.mp (block_card hD hd a)).2,Nat.lt_floor_add_one X]

/-- Passing from the exact number of terms to the ideal length costs at most two. -/
theorem block_rounding {X : ℝ} {D : ℕ} (hD : 0 < D) (hd : (D:ℝ) ≤ X) (a : ℤ)
    (I : ι → Arc) (z : ℝ) :
    |z-X/D*boxVol I| ≤ |z-(block X D a).card*boxVol I| + 2 := by
  let M : ℝ := (block X D a).card
  calc
    _ = |(z-M*boxVol I) + (M-X/D)*boxVol I| := congrArg abs (by ring)
    _ ≤ _ := by
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul,abs_of_nonneg (boxVol_bounds _).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (boxVol_bounds _).2).trans
        (block_card hD hd a)

variable [DecidableEq ι]

/-- Discrepancy on every supported arithmetic progression, with arbitrary
real block origin and endpoint conventions. The only external mathematical
input beyond the supplied slopes and their independence is (C). -/
theorem discrepancy (H : CoordinateSubspace) (S : Finset Nat.Primes) {α b : ι → ℝ}
    (hF : ∀ i, (α i:ℂ) ∈ curvePeriodField)
    (hα : LinearIndependent ℚ (fun i : Option ι => i.elim 1 α)) (u : ℕ → ι → ℝ)
    (hu : ∀ i, Err 1 (fun n => u n i - (α i*n+b i))) : Discrepancy S u := by
  intro ε hε
  obtain ⟨m,hm,he⟩ := choose_order hε
  obtain ⟨C,hC,h⟩ := smooth_power H S hF hα b hε hm
  let B := 4*(Fintype.card ι:ℝ)*(2*m+6)
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨C+B+2,by positivity,?_⟩
  filter_upwards [tendsto_nat_floor_atTop.eventually (displacement hu hε),
    eventually_ge_atTop (1:ℝ)] with X hx hX
  intro D hD hd a I
  let N := ⌊X⌋₊
  have hdn : D ≤ N := Nat.le_floor hd
  have hp : 0 < D := hD ▸ sPart_pos S D
  have hn : 0 < N := hp.trans_le hdn
  have hf : (N:ℝ) ≤ X := Nat.floor_le (zero_le_one.trans hX)
  have hw : ∀ n ∈ block X D a, ∀ i, |α i*n+b i - u n i| ≤ (N:ℝ)^ε/N :=
    fun n h' i => hx i n (Nat.cast_le.mp (hf.trans (mem_block.mp h').1))
  have hs := h N D hdn hD _ (block_image hp hd a)
  have ha := smooth_to_sharp hn _ u _ (by positivity) hw hs I
  have hc := smoothing_cost hn hm hε he (block_size hp hd a) (Fintype.card ι)
  have hu' := Real.rpow_le_rpow (Nat.cast_nonneg N) hf hε.le
  have hv := Real.one_le_rpow hX hε.le
  refine (block_rounding hp hd a I _).trans ?_
  refine (add_le_add (ha.trans (add_le_add le_rfl hc)) le_rfl).trans ?_
  change C * (N:ℝ)^ε + B * (N:ℝ)^ε + 2 ≤ _
  linarith only [mul_le_mul_of_nonneg_left hu' hC.le,
    mul_le_mul_of_nonneg_left hu' hb, hv]

end OddZeta.Asym

#lint+ docBlameThm
