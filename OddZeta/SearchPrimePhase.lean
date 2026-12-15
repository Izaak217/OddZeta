module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SearchPrimeDistance
public import OddZeta.RaysTail
/-! # OddZeta.SearchPrimePhase · v0.3.1 -/

@[expose] public section

namespace OddZeta.Search
open Finset Real

open Filter

/-- The absolute value is unchanged by the sign in the ray convention. -/
theorem phase_ray (n e : ℕ) : |phase n (n+e)| = |Witness.ray 4 1 n e| := by
  rw [Witness.ray,Witness.signedGrid_one,one_mul,mul_assoc,abs_mul,
    abs_pow,abs_neg,abs_one,one_pow,one_mul,phase,Q_grid]
  rfl

/-- Elementary lower bound for the logarithmic delay used in the search. -/
theorem E_lower {n : ℕ} (hn : 0<n) : log n ≤ (E n:ℝ)*log 2 := by
  have h : (n:ℝ) ≤ 2^E n := by exact_mod_cast Nat.le_pow_clog (by decide : 1<2) n
  have hh := log_le_log (Nat.cast_pos.mpr hn) h
  rwa [log_pow] at hh

/-- No active phase occurs after the stated binary logarithmic cutoff.
The ray bound has coefficient 3/4 relative to that cutoff. -/
theorem late_phase :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n+E n < N → |phase n N| < 1/2 := by
  filter_upwards [Asym.Ray.active (by decide : 0<1) (by decide : 0<4),
    eventually_gt_atTop (0:ℕ)] with n ha hn
  intro N hN
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (show n≤N by omega)
  rw [phase_ray]
  by_contra! h
  have h₁ := ha e h
  rw [Asym.Ray.point] at h₁
  norm_num at h₁
  have hp : 0 < log 2 := by linarith [log_two_gt_d9]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h₁
  have he : (E n:ℝ) < e := by exact_mod_cast (show E n < e by omega)
  nlinarith only [h₁,E_lower hn,mul_lt_mul_of_pos_right he hp,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (E n)) hp.le]

/-- A phase within one half of zero has its smallest distance there,
uniformly over all integer corrections. -/
theorem late_distance {x : ℝ} (hx : |x| < 1/2) (a : ℤ) : |x| ≤ |x-a| := by
  by_cases h : a = 0
  · simp [h]
  have h₁ : (1:ℝ) ≤ |(a:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |a| from by have := abs_pos.mpr h; omega)
  have h₂ := abs_sub_abs_le_abs_sub (a:ℝ) x
  rw [abs_sub_comm] at h₂
  linarith only [h₁,h₂,hx]

end OddZeta.Search

#lint+ docBlameThm

