module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowStrip
/-! # OddZeta.SingleRowMovingLoss · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Kernel Kernel.Den Filter

/-- Full supremum over the original double-grid corrections with the
starting point N free. -/
noncomputable def movingDeviation (k n N : ℕ) : ℝ :=
  ⨆ a : ℤ, |log (moving k n N a).den - movingCenter (k+3) n N|

/-- Every retained prime outside the zero set gives equality, including
primes outside the full binomial range. -/
theorem strip_exact {n N k p : ℕ} (hn : 0<n) (hl : n≤N) (hk : 3≤k)
    (hroom : (orderScale k:ℝ)*(cube (N+n:ℕ))^2 ≤ (N+n:ℕ))
    (hp : p.Prime) (ho : p ∉ stripDiscard k n N) (hz : p ∉ movingZeros n N) (a : ℤ) :
    (moving k n N a).den.factorization p = (numCenter (k+3) (N+n) n).factorization p := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨hb,hs,hdn,hdN,hr⟩ := strip_data hn hl hroom hp ho
  rcases lt_or_ge (N+n) p with ht | ht
  · have he := (coarse_cap hb hs).2 ht
    have hq := ((Nat.factorization_le_iff_dvd (Rat.den_ne_zero _)
      (coarse_pos k (N+n)).ne').mpr (moving_coarse hn hl k a)) p
    have hw := ((Nat.factorization_le_iff_dvd (numCenter_pos (by omega : n≤N+n) (k+3)).ne'
      (coarse_pos k (N+n)).ne').mpr (numCenter_coarse (by omega) k)) p
    omega
  exact moving_exact hn hl hk hb hs hdn hdN (hr ht) hz a

/-- Uniform cost for the moving prime supports at any index ratio. -/
theorem moving_loss {k : ℕ} (hk : 3≤k) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n≤N →
      movingDeviation k n N ≤ C*(cube (N+n:ℕ))^2+((k:ℝ)+5)*mass (movingZeros n N) := by
  obtain ⟨L,hL,hpsi⟩ := prime_power_error
  let C := log (orderScale k)+((k:ℝ)+5)*(stripCost k+L)
  have hc := stripCost_pos k
  have ho := log_natCast_nonneg (orderScale k)
  obtain ⟨n₀,hroom⟩ := eventually_atTop.mp (cube_room (orderScale k))
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [eventually_ge_atTop n₀,eventually_gt_atTop (0:ℕ)] with n hx hn
  intro N hl
  let X := N+n
  have hX : 0<X := by unfold X; omega
  have hr := hroom X (by unfold X; omega)
  have hh := cube_one (by exact_mod_cast hX : 1 ≤ (X:ℝ))
  have h1 := mul_le_mul_of_nonneg_left (one_le_pow₀ hh (n:=2)) ho
  have h2 := (hpsi X).trans (mul_le_mul_of_nonneg_left (cube_cost hX).1 hL.le)
  have h3 := strip_mass (k:=k) (by omega) hn hl
  rw [movingDeviation,movingCenter_log]
  apply ciSup_le
  intro a
  have ht : LocalOrders (moving k n N a).den (numCenter (k+3) X n)
      (movingZeros n N) (2*((k:ℝ)+5)) (2*(C*(cube X)^2)) := by
    refine ⟨stripDiscard k n N,?_,fun p hp ho hz => strip_exact hn hl hk hr hp ho hz a,?_⟩
    · rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      refine (moving_weight hn hl k a _).trans ?_
      unfold C
      change mass (stripDiscard k n N) ≤ stripCost k*(cube X)^2 at h3
      linarith only [h1,mul_le_mul_of_nonneg_left (add_le_add h3 h2)
        (by positivity : (0:ℝ) ≤ k+5)]
    · intro p hp hd
      have hpr := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
      let _ : Fact p.Prime := ⟨hpr⟩
      obtain ⟨hb,hs,_⟩ := strip_data hn hl hr hpr hd
      refine (gap_le (coarse_pos k X) (moving_coarse hn hl k a)
        (numCenter_coarse (by unfold X; omega) k) p).trans ?_
      rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact_mod_cast (coarse_cap hb hs).1
  refine (ht.deviation (Rat.den_pos _) (numCenter_pos (by unfold X; omega) _) (by positivity)).trans_eq ?_
  unfold X
  ring

end OddZeta.SingleRow

#lint+ docBlameThm

