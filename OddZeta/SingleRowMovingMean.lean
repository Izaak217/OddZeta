module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowMovingLoss
/-! # OddZeta.SingleRowMovingMean · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Filter

/-- Every zero support is dominated by the same fixed-b slice across
the whole range of starting points. -/
theorem moving_incidence (n : ℕ) :
    ∑ N ∈ Ico n (3*n), mass (movingZeros n N) ≤ 2048*log 4*n*(cube n)^2 := by
  refine incidence_four (X:=n) ?_ ?_ ?_
  · intro N hN
    exact mem_range.mpr (by have := (mem_Ico.mp hN).2; omega)
  · intro N hN p hp
    obtain ⟨hu,hpr⟩ := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    exact Nat.mem_primesLE.mpr ⟨by have := (mem_Ico.mp hN).2; omega,hpr⟩
  · intro p hp
    have hp' := Nat.prime_of_mem_primesLE hp
    let _ : Fact p.Prime := ⟨hp'⟩
    exact ⟨fixedZeros p (n%p),fixed_zeros (Nat.mod_lt n hp'.pos),
      fun _ _ h => (mem_filter.mp h).2⟩

/-- The two-thirds weight scale on the strip is uniformly bounded by
four times its value at n. -/
theorem cube_strip {n N : ℕ} (hu : N<3*n) :
    (cube (N+n:ℕ))^2 ≤ 4*(cube n)^2 := by
  have hn : 0<n := by omega
  have hc := cube_pos (Nat.cast_pos (α:=ℝ) |>.mpr hn)
  have h : cube (N+n:ℕ) ≤ 2*cube n := by
    apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
    rw [mul_pow,cube_pow (by positivity),cube_pow (by positivity)]
    exact_mod_cast (by omega : N+n≤2^3*n)
  have hl := cube_pos (Nat.cast_pos (α:=ℝ) |>.mpr (show 0<N+n by omega))
  refine (pow_le_pow_left₀ hl.le h 2).trans_eq ?_
  ring

/-- Full free-start mean in Proposition 5.6 for every s≥6. The factor
in front of the sum is 1/n, as in the manuscript. -/
theorem moving_mean {k : ℕ} (hk : 3≤k) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      (∑ N ∈ Ico n (3*n), movingDeviation k n N)/n ≤ C*(n:ℝ)^((2:ℝ)/3) := by
  obtain ⟨U,hU,h⟩ := moving_loss hk
  have hl := log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  refine ⟨8*U+((k:ℝ)+5)*2048*log 4,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℕ)] with n h₁ hn
  have hb : ∀ N ∈ Ico n (3*n), movingDeviation k n N ≤
      U*(4*(cube n)^2)+((k:ℝ)+5)*mass (movingZeros n N) := by
    intro N hN
    obtain ⟨hl,hu⟩ := mem_Ico.mp hN
    exact (h₁ N hl).trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (cube_strip hu) hU.le) _)
  rw [div_le_iff₀ (Nat.cast_pos (α:=ℝ) |>.mpr hn),← cube_sq (by positivity)]
  refine (sum_le_sum hb).trans ?_
  rw [sum_add_distrib,sum_const,Nat.card_Ico,show 3*n-n=2*n by omega,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (moving_incidence n) (by positivity : (0:ℝ) ≤ k+5)]

end OddZeta.SingleRow

#lint+ docBlameThm

