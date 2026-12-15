module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowLate
public import OddZeta.SingleRowCost
/-! # OddZeta.SingleRowTriple · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den Filter
open scoped Topology

/-- The fixed-delay phase has an irrational limiting slope on the double
grid at every positive Taylor order. -/
theorem double_affine {k : ℕ} (hk : 0 < k) (e : ℕ) :
    AffineLimit (fun n => Witness.ray k 1 n e) := by
  have h := Asym.Ray.slope_transcendental one_pos hk
  refine ⟨_,_,?_,affine_limit (known_ray one_pos hk e)⟩
  rw [Asym.Ray.multiplier_eq one_pos]
  have ht := h.irrational.div_natCast (pow_ne_zero e (by decide : (16:ℕ) ≠ 0))
  norm_num at ht ⊢
  exact ht

/-- Uniform triple exponent, also meaningful when it is nonpositive. -/
noncomputable def tripleRate (k : ℕ) : ℝ := 2*((k:ℝ)+3)-((k:ℝ)+11)*log 2

/-- Strict positivity of the triple exponent for all s≥5. -/
theorem tripleRate_pos {k : ℕ} (hk : 2 ≤ k) : 0 < tripleRate k := by
  have h : (2:ℝ) ≤ k := by exact_mod_cast hk
  unfold tripleRate
  nlinarith only [h,Real.log_two_lt_d9,mul_lt_mul_of_pos_left Real.log_two_lt_d9
    (by positivity : (0:ℝ)<k+11)]

/-- The rate in the height comparison minus the grid and carry losses. -/
theorem tripleRate_eq (k : ℕ) :
    tripleRate k = heightRate k 1 - ((k:ℝ)+5)*log 2 - gridRate 1 := by
  rw [height_two,grid_two,tripleRate]
  ring

/-- Three consecutive rows at every order. A single index in every
late triple works simultaneously for all corrections. The argument covers
every fixed delay, extending the two stated delays of the corollary. -/
theorem three_consecutive {k : ℕ} (hk : 0 < k) (e : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ r : ℕ, n ≤ r ∧ r ≤ n+2 ∧
      exp ((tripleRate k - ε)*n) ≤ least k 1 e r := by
  obtain ⟨δ,hδ,hclear⟩ := two_clear_of_three (double_affine hk e)
  have hη : 0 < ε/3 := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((grid_limit one_pos).eventually
    (gt_mem_nhds (by linarith : gridRate 1 < gridRate 1+ε/3)))
  have hg : 0 < gridRate 1+ε/3 := by
    rw [grid_two]
    have := log_pos (by norm_num : (1:ℝ)<2)
    positivity
  let B := (2*(gridRate 1+ε/3)-log δ)/(ε/3)
  filter_upwards [hclear,strong_pair hk e hη,eventually_ge_atTop N,eventually_gt_atTop (0:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop B)]
    with n h1 h2 hn hp hlarge
  obtain ⟨i,j,hi,hij,hj,hdi,hdj⟩ := h1
  obtain ⟨r,hr,hq⟩ := h2 i j hi hij hj
  have hd : δ ≤ distZ (Witness.ray k 1 r e) := by
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hdi
    exact hdj
  simp only [mem_insert,mem_singleton] at hr
  have hr' : 0 < r := by omega
  have hrn : (r:ℝ) ≤ n+2 := by exact_mod_cast (show r ≤ n+2 by omega)
  have hgrid := ((div_lt_iff₀ (Nat.cast_pos (α:=ℝ) |>.mpr hr')).mp
    (hN r (by omega))).le.trans (mul_le_mul_of_nonneg_left hrn hg.le)
  have hbig := (div_le_iff₀ hη).mp hlarge
  obtain ⟨a,b,hlo,_⟩ := least_sandwich one_pos hr' hd
  have hden := Rat.den_pos (corrected k 1 e r a)
  have hpos := grid_pos one_pos hr'
  refine ⟨r,by omega,by omega,le_trans ?_ hlo⟩
  rw [← log_le_log_iff (by positivity) (by positivity),log_exp,log_div (by positivity) hpos.ne',
    log_mul (by positivity) hδ.ne',tripleRate_eq]
  linarith only [hq a,hgrid,hbig]

end OddZeta.SingleRow

#lint+ docBlameThm

