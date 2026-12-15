module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowMeanCenter
/-! # OddZeta.SingleRowMeanDiff · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Chebyshev Filter

/-- The logarithm grows at most twice as fast as the square root. -/
theorem log_sqrt_bound {x : ℝ} (hx : 0 < x) : log x ≤ 2*√x := by
  have h := log_le_sub_one_of_pos (sqrt_pos.mpr hx)
  rw [log_sqrt hx.le] at h
  linarith

/-- The diagonal center error is O(√X) uniformly over a dyadic block. -/
theorem center_error :
    ∃ L : ℝ, 0<L ∧ ∀ X n : ℕ, 0<n → n<2*X → ∀ s : ℕ,
      |log (center s 2 n) - diagCenter s n| ≤ L*√(X:ℝ) := by
  obtain ⟨C,hC,h⟩ := prime_power_error
  refine ⟨8+2*C,by positivity,fun X n hn hu s => (diag_center_diff hn s).trans ?_⟩
  have ht : (2*n+1:ℕ) ≤ 4*X := by omega
  have hs : √((2*n+1:ℕ):ℝ) ≤ 2*√(X:ℝ) := by
    refine (sqrt_le_sqrt (Nat.cast_le (α:=ℝ) |>.mpr ht)).trans_eq ?_
    rw [Nat.cast_mul,Nat.cast_ofNat,sqrt_mul (by norm_num),show √4=2 by rw [show (4:ℝ)=2^2 by norm_num,sqrt_sq (by norm_num)]]
  have h1 := log_sqrt_bound (by positivity : 0<((2*n+1:ℕ):ℝ))
  have h2 := mul_le_mul_of_nonneg_left
    ((sqrt_le_sqrt (Nat.cast_le (α:=ℝ) |>.mpr (Nat.le_succ (2*n)))).trans hs) hC.le
  linarith only [hs,h1,h2,h (2*n:ℕ)]

/-- The exact supremum D(n) in the one-parameter mean and tail. -/
noncomputable def diagDeviation (k e n : ℕ) : ℝ :=
  ⨆ a : ℤ, |log (corrected k 1 e n a).den - diagCenter (k+3) n|

/-- One center error controls the entire family of corrections. -/
theorem diag_sup {X n k e : ℕ} {L : ℝ} (hn : 0<n)
    (hd : |log (center (k+3) 2 n) - diagCenter (k+3) n| ≤ L*√(X:ℝ)) :
    diagDeviation k e n ≤ (⨆ a : ℤ, deviation k 1 e n a) + L*√(X:ℝ) := by
  obtain ⟨a,ha,hm⟩ := deviation_max one_pos hn k e
  rw [diagDeviation,ha]
  apply ciSup_le
  intro z
  have ht := hm z
  rw [deviation_eq] at ht
  exact (abs_sub_le _ _ _).trans (add_le_add ht hd)

/-- The cube-root cutoff controls both the prime-power cost and both
terms in X/M + M². -/
theorem cube_cost {X : ℕ} (hx : 0<X) :
    let M := ⌊cube X⌋₊
    √(X:ℝ) ≤ (cube X)^2 ∧
      (X:ℝ)/M+√(X:ℝ)+(M:ℝ)^2 ≤ 4*(cube X)^2 := by
  have h1 : (1:ℝ) ≤ X := by exact_mod_cast hx
  obtain ⟨hm,hl,hu,_⟩ := cube_floor h1
  have hs : √(X:ℝ) ≤ (cube X)^2 := by
    rw [sqrt_le_iff]
    refine ⟨sq_nonneg _,?_⟩
    have hc := cube_one h1
    have h := mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ X)
    calc
      _ ≤ X*cube X := by simpa only [mul_one] using h
      _ = (cube X)^3*cube X := by rw [cube_pow (by positivity)]
      _ = _ := by ring
  let M := ⌊cube X⌋₊
  have hd : (X:ℝ)/M ≤ 2*(cube X)^2 := by
    apply (div_le_iff₀ (Nat.cast_pos (α:=ℝ) |>.mpr hm)).mpr
    have h := mul_le_mul_of_nonneg_left hu (sq_nonneg (cube X))
    nlinarith only [h,cube_pow (Nat.cast_nonneg (α:=ℝ) X)]
  refine ⟨hs,?_⟩
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2
  nlinarith only [hd,hs,h]

/-- Any fixed multiple of the square of the cutoff eventually fits below X. -/
theorem cube_room (K : ℝ) : ∀ᶠ X : ℕ in atTop, K*(cube X)^2 ≤ X := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (K^3)),eventually_ge_atTop (1:ℕ)] with X h hx
  have he : K ≤ cube X := by
    apply le_of_pow_le_pow_left₀ (n:=3) (by decide)
      (cube_pos (show 0 < (X:ℝ) by positivity)).le
    rwa [cube_pow (by positivity)]
  calc
    _ ≤ cube X*(cube X)^2 := mul_le_mul_of_nonneg_right he (sq_nonneg _)
    _ = _ := by rw [← pow_succ',cube_pow (by positivity)]

end OddZeta.SingleRow

#lint+ docBlameThm

