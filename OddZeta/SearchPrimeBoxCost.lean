module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SearchPrimeCover
/-! # OddZeta.SearchPrimeBoxCost · v0.3.1 -/

@[expose] public section

namespace OddZeta.Search
open Finset Real

open Kernel Kernel.Den SingleRow Filter

/-- The polynomial factor outside the common denominator is at most
1626 n⁴ on a box of span at most n meeting the strip. -/
theorem box_poly {b : Box} {n N : ℕ} (hn : 0<n) (hi : b.Inside n N)
    (hu : N<3*n) (hs : b.span≤n) :
    1+b.span*b.large*(1+4*b.span) ≤ 1626*n^4 := by
  have ht : b.hi+b.right ≤ 5*n := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hi
    unfold Box.span at hs
    omega
  have hl : b.large ≤ 13*(5*n)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
  have hp : 1 ≤ n^4 := one_le_pow₀ hn
  calc
    _ ≤ n^4+n*(13*(5*n)^2)*(5*n) :=
      Nat.add_le_add hp (Nat.mul_le_mul (Nat.mul_le_mul hs hl) (by omega))
    _ = _ := by ring

/-- Explicit bound with a free positive supporting-line parameter. -/
theorem height_line {b : Box} {n N : ℕ} (hn : 0<n) (hb : b.Valid) (hi : b.Inside n N)
    (hu : N<3*n) (hs : b.span≤n) {t : ℝ} (ht : 0<t) :
    log b.height ≤ (1+88*(t+8))*b.span + 176*n/t + (1627+4*log n) := by
  have hc := Box.common_pos hb
  have hd := Box.clearing_pos hb
  let f := 1+b.span*b.large*(1+4*b.span)
  have hf : 0<f := by unfold f; omega
  have hp : log (f:ℝ) ≤ 1626+4*log n := by
    refine (log_le_log (Nat.cast_pos.mpr hf) (Nat.cast_le.mpr (box_poly hn hi hu hs))).trans ?_
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      log_mul (by norm_num) (by positivity),log_pow,Nat.cast_ofNat]
    exact add_le_add_left (log_le_self (by norm_num)) _
  change log ((b.clearing*f:ℕ):ℝ) ≤ _
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity),Box.clearing,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,log_mul (by positivity) (by positivity),
    log_pow,log_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_ofNat]
  have he := mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [log_two_lt_d9])
    (by positivity : 0 ≤ (b.span:ℝ)+1)
  have hh := common_line hb hi hu ht
  convert (add_le_add (add_le_add he (mul_le_mul_of_nonneg_left hh
    (by norm_num : (0:ℝ)≤11))) hp) using 1
  ring

/-- The elementary logarithmic overhead is negligible uniformly in
all boxes at the same order. -/
theorem box_overhead {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, 1627+4*log n ≤ ε*n := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (16/ε)),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (3254/ε)),
    eventually_gt_atTop (0:ℕ)] with n h h' hn
  have h1 := log_power (T:=8/ε) (by exact_mod_cast hn : 1≤(n:ℝ)) 1 (by norm_num; convert h using 1; ring)
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ he] at h1
  have h2 := (div_le_iff₀ he).mp h'
  linarith only [h1,h2]

/-- The height of any sufficiently narrow box is subexponential on
the order scale. The ratio bound is uniform for all admissible boxes. -/
theorem box_height_small {ε : ℝ} (he : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, N<3*n → ∀ b : Box, b.Valid →
      b.Inside n N → (b.span:ℝ) ≤ δ*n → log b.height ≤ ε*n := by
  let t := 528/ε
  let c := 1+88*(t+8)
  have ht : 0<t := by unfold t; positivity
  have hc : 0<c := by unfold c; positivity
  refine ⟨min 1 (ε/(3*c)),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),box_overhead (show 0<ε/3 by positivity)]
    with n hn hlog
  intro N hu b hb hi hs
  have h1 := hs.trans (mul_le_mul_of_nonneg_right
    (min_le_left _ _) (Nat.cast_nonneg (α:=ℝ) n))
  rw [one_mul] at h1
  have h2 := hs.trans (mul_le_mul_of_nonneg_right
    (min_le_right _ _) (Nat.cast_nonneg (α:=ℝ) n))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h2
  have h3 : 176*(n:ℝ)/t = (ε/3)*n := by unfold t; field_simp; ring
  refine (height_line hn hb hi hu (by exact_mod_cast h1) ht).trans ?_
  change c*b.span+176*n/t+(1627+4*log n) ≤ ε*n
  linarith only [h2,h3,hlog]

end OddZeta.Search

#lint+ docBlameThm

