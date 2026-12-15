module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowChord
public import OddZeta.SingleRowBuckets
/-! # OddZeta.SingleRowIsolated · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Filter Asym Asymptotics

/-- On every sufficiently late dyadic block only a bounded number of
values can be closer than n⁻³ to an integer. The bound depends on the
model coefficients and the asymptotic remainder, never on X. -/
theorem sparse_phase {f : ℕ → ℝ} {a b c d : ℝ} (hc : c ≠ 0)
    (hr : Err 3 (fun n => f n - model a b c d n)) :
    ∃ T : ℕ, ∀ᶠ X : ℕ in atTop, ∃ S : Finset ℕ, S.card ≤ T ∧
      ∀ n ∈ Ico X (2*X), n ∉ S → 1/(n:ℝ)^3 ≤ distZ (f n) := by
  obtain ⟨C,hC⟩ := IsBigO.bound hr
  let E := |C| + 1
  have he : 0 < E := by unfold E; positivity
  have hc' := abs_pos.mpr hc
  obtain ⟨D,hD⟩ := exists_nat_gt (32*E/ |c|)
  obtain ⟨L,hL⟩ := exists_nat_gt (2*|c| + 2*E)
  have hd : 0 < (D:ℝ) := (by positivity : 0 < 32*E/ |c|).trans hD
  have hl : 0 < (L:ℝ) := (by positivity : 0 < 2*|c| + 2*E).trans hL
  have hd' : 32*E < |c| * (D:ℝ)^2 := by
    have h1 : 1 ≤ (D:ℝ) := Nat.one_le_cast.mpr (Nat.cast_pos.mp hd)
    rw [mul_comm |c|]
    exact ((div_lt_iff₀ hc').mp hD).trans_le
      (mul_le_mul_of_nonneg_right (by nlinarith : (D:ℝ) ≤ (D:ℝ)^2) hc'.le)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hC
  refine ⟨2*L*D*2,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),eventually_ge_atTop N,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (6*|d| / |c|))] with X hx hX hsize
  let S := (Ico X (2*X)).filter fun n => distZ (f n) < 1/(n:ℝ)^3
  have hs : S ⊆ Ico X (2*X) := filter_subset _ _
  have hnear (n : ℕ) (hn : n ∈ S) : |(round (f n):ℝ)-model a b c d n| ≤ E/(X:ℝ)^3 := by
    have hxn := (mem_Ico.mp (hs hn)).1
    have hp := hx.trans_le hxn
    have h0 := (mem_filter.mp hn).2
    have h1 := hN n (hX.trans hxn)
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg
      (by unfold eps; positivity : 0 ≤ eps n^3),eps,div_pow,one_pow] at h1
    have h2 : |(round (f n):ℝ) - f n| < 1/(n:ℝ)^3 := by rw [abs_sub_comm]; exact h0
    refine (abs_sub_le _ (f n) _).trans (le_trans ?_
      (div_le_div_of_nonneg_left he.le (by positivity : 0 < (X:ℝ)^3)
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hxn) 3)))
    unfold E
    rw [add_div,show |C| / (n:ℝ)^3=|C| * (1/(n:ℝ)^3) by ring]
    linarith only [h1,h2,mul_le_mul_of_nonneg_right (le_abs_self C)
      (by positivity : 0 ≤ 1/(n:ℝ)^3)]
  refine ⟨S,separated_count hx (Nat.cast_pos.mp hd) (Nat.cast_pos.mp hl) S hs ?_,?_⟩
  · intro x hx' y hy z hz hxy hyz h1 h2 h3
    have hx0 := (mem_Ico.mp (hs hx')).1
    have hz0 := (mem_Ico.mp (hs hz)).2
    have h4 : 6*|d| ≤ |c| * X := by rw [mul_comm |c|]; exact (div_le_iff₀ hc').mp hsize
    exact no_integer_chord (by exact_mod_cast hx : 1 ≤ (X:ℝ)) (Nat.cast_le.mpr hx0) hxy hyz
      (by exact_mod_cast hz0.le) hd hd' he hL h4
      (by rw [le_sub_iff_add_le']; exact_mod_cast h1)
      (by rw [le_sub_iff_add_le']; exact_mod_cast h2)
      (by rw [mul_sub,sub_lt_iff_lt_add']; exact_mod_cast h3)
      (hnear x hx') (hnear y hy) (hnear z hz)
  · intro n hn hns
    exact le_of_not_gt fun h => hns (mem_filter.mpr ⟨hn,h⟩)

/-- The sparsity conclusion for the signed phase on every actual grid. -/
theorem ray_sparse {A k : ℕ} (hA : 0 < A) (hk : 0 < k) (e : ℕ) :
    ∃ T : ℕ, ∀ᶠ X : ℕ in atTop, ∃ S : Finset ℕ, S.card ≤ T ∧
      ∀ n ∈ Ico X (2*X), n ∉ S → 1/(n:ℝ)^3 ≤ distZ (Witness.ray k A n e) := by
  obtain ⟨a,b,c,d,hc,h⟩ := phase_model hA hk e
  exact sparse_phase hc h

end OddZeta.SingleRow

#lint+ docBlameThm

