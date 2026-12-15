module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowActual
public import OddZeta.SingleRowCube
/-! # OddZeta.SingleRowEnergy · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

/-- Cauchy--Schwarz on the complete weight of a short block. The
combination K²E bounds all off-diagonal intersections. -/
theorem block_weight {I P : Finset ℕ} {M : ℕ → Finset ℕ} {U V E X : ℝ}
    (hX : 0<X) (hU : 0 ≤ U) (hV : 0 ≤ V) (hE : 0 ≤ E)
    (hP : mass P ≤ U*X) (hM : ∀ n ∈ I, M n ⊆ P)
    (hp : ∀ n ∈ I, ∀ m ∈ I, n ≠ m → mass (M n ∩ M m) ≤ E)
    (hI : (I.card:ℝ)^2*E ≤ V*X) :
    ∑ n ∈ I, mass (M n) ≤ (1+U*(1+V))*X := by
  let W := ∑ n ∈ I, mass (M n)
  have hw : 0 ≤ W := sum_nonneg fun n _ => mass_nonneg _
  have hs : W^2 ≤ U*X*(W+V*X) :=
    (mass_square I P M hM).trans (mul_le_mul hP
      ((overlap_sum I M hE hp).trans (add_le_add_right hI W))
      (sum_nonneg fun n _ => sum_nonneg fun m _ => mass_nonneg _) (by positivity))
  rcases le_or_gt W X with h | h
  · exact h.trans (by nlinarith only [mul_nonneg (mul_nonneg hU
      (show 0≤1+V by positivity)) hX.le])
  have hpos := hX.trans h
  apply le_of_mul_le_mul_right _ hpos
  change W*W ≤ _
  rw [← sq]
  refine hs.trans ?_
  have h' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.le hV)
    (mul_nonneg hU hX.le)
  nlinarith only [h',mul_nonneg hX.le hw]

/-- Width scale used for the local mean. -/
noncomputable def meanWidth (x : ℝ) : ℝ := cube (x/log x)

/-- Comparison between the logarithmic width and endpoint losses. -/
theorem mean_width {X : ℝ} (hx : 1 ≤ X) (hX : 120 ≤ log X) :
    1 ≤ meanWidth X ∧ log X ≤ meanWidth X ∧
    (meanWidth X)^3*log X = X := by
  have hp : 0 < log X := by linarith
  have hl := log_power (T:=1) hx 4 (by norm_num; linarith)
  have ht : (log X)^3 ≤ X/log X := by
    rw [le_div_iff₀ hp]
    simpa only [one_mul,pow_succ] using hl
  have hu := cube_pos (by positivity : 0<X/log X)
  have hs : log X ≤ meanWidth X := by
    apply le_of_pow_le_pow_left₀ (n:=3) (by decide) hu.le
    rw [cube_pow (by positivity)]
    exact ht
  refine ⟨by linarith,hs,?_⟩
  rw [meanWidth,cube_pow (by positivity),div_mul_cancel₀ _ hp.ne']

/-- A row pair closer than the width has a common-prime loss
O(H log X), including the entire endpoint contribution. -/
theorem local_overlap {X k e n m : ℕ} (hx : 1<X) (hX : 120 ≤ log X) (he : e≤1)
    (hn : n ∈ Ico X (2*X)) (hm : m ∈ Ico X (2*X))
    (hlt : n<m) (hwidth : (m:ℝ)-n ≤ meanWidth X) :
    mass (failed k 1 e n ∩ failed k 1 e m) ≤
      overlapConstant 1 1 * (3*meanWidth X*log X) := by
  have he' : (e:ℝ) ≤ 1*log X := by linarith [show (e:ℝ)≤1 by exact_mod_cast he]
  have h := failed_overlap (k:=k) one_pos hx (by linarith) zero_le_one he' n hn m hm hlt
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (overlap_pos 1 zero_le_one).le)
  have hl : 1 ≤ (m:ℝ)-n := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 1+n ≤ m by omega)
  have h1 := (mean_width (by exact_mod_cast hx.le : 1 ≤ (X:ℝ)) hX).2.1
  have h2 : log (X/((m:ℝ)-n)) ≤ log X :=
    log_le_log (div_pos (by positivity) (by linarith)) (div_le_self (by positivity) hl)
  rw [entropy]
  have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0≤(m:ℝ)-n)
  have h4 := mul_le_mul_of_nonneg_right hwidth (by linarith : 0≤log X)
  have h5 := mul_le_mul_of_nonneg_right h1 (by linarith : 0≤log X)
  have h6 := mul_le_mul_of_nonneg_left (by linarith : 1≤log X)
    (by linarith : 0 ≤ meanWidth X)
  linarith only [h3,h4,h5,h6,hwidth]

end OddZeta.SingleRow

#lint+ docBlameThm

