module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SearchPrimePersistent
public import Mathlib.NumberTheory.LSeries.WeakPNT
/-! # OddZeta.SearchPrimeHorizontal · v0.3.1 -/

@[expose] public section

namespace OddZeta.Search
open Finset Real

open Kernel Kernel.Den SingleRow Chebyshev Filter
open scoped Topology

/-- Weak PNT on all sufficiently large real arguments in relative-error
form. -/
theorem theta_relative {ε : ℝ} (he : 0<ε) :
    ∀ᶠ x : ℝ in atTop, |theta x - x| ≤ ε*x := by
  filter_upwards [(Metric.tendsto_nhds.mp tendsto_theta_div_atTop ε he),
    eventually_gt_atTop (0:ℝ)] with x h hx
  rw [Real.dist_eq,show theta x/x-1=(theta x-x)/x by field_simp] at h
  exact (le_of_lt ((div_lt_iff₀ hx).mp (by simpa only [abs_div,abs_of_pos hx] using h)))

/-- Uniform weak PNT on a fixed compact range of positive multiples
of n. Real endpoints need no separate prime-boundary convention. -/
theorem theta_window {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, (n:ℝ) ≤ 4*x → x ≤ 5*n →
      |theta x - x| ≤ ε*n := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp (theta_relative (show 0<ε/5 by positivity))
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (4*R))] with n hn
  intro x hx hu
  refine (hR x (by linarith)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hu he.le]

/-- Uniform persistent-prime mass lower bound at every later start,
with the unapproximated binomial logarithm. -/
theorem persistent_lower {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n≤N →
      ((N+n:ℕ):ℝ) - log (T n N) - ε*(N+n:ℕ) ≤ mass (persistent n N) := by
  obtain ⟨P,hP⟩ := eventually_atTop.mp (cube_room (2*stripCost 4/ε))
  obtain ⟨R,hR⟩ := eventually_atTop.mp (theta_relative (show 0<ε/2 by positivity))
  filter_upwards [eventually_ge_atTop P,eventually_gt_atTop (0:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop R)] with n hn h0 h'
  intro N hl
  have ht := hR ((N+n:ℕ):ℝ) (h'.trans (Nat.cast_le.mpr (by omega : n≤N+n)))
  have hc := hP (N+n) (by omega)
  rw [div_mul_eq_mul_div,div_le_iff₀ he] at hc
  linarith only [persistent_mass h0 hl,(abs_le.mp ht).1,hc]

/-- The horizontal lower bound of Appendix A with the K₀ supplement,
uniform even when N/n is unbounded. -/
theorem horizontal {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n≤N →
      7*(((N+n:ℕ):ℝ)-log (T n N))+7*log (K0 n N) ≤
        log (qmin n N)+ε*(N+n:ℕ) := by
  filter_upwards [persistent_lower (show 0<ε/7 by positivity),eventually_room,
    eventually_gt_atTop (0:ℕ)] with n h hr hn
  intro N hl
  linarith only [h N hl,joint_weight hn hl (hr N)]

/-- In particular the denominator itself satisfies (horizlow). -/
theorem horizontal_lower {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, n≤N →
      7*(((N+n:ℕ):ℝ)-log (T n N))-ε*(N+n:ℕ) ≤ log (qmin n N) := by
  filter_upwards [horizontal he] with n h
  intro N hl
  linarith only [h N hl,log_natCast_nonneg (K0 n N)]

end OddZeta.Search

#lint+ docBlameThm

