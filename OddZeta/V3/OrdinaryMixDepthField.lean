module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixDepthTransport
public import OddZeta.V3.OrdinaryMixDepthDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixDepthField · v3.0.0

Exact curve-period membership of the numerical double sums by
successive ordinary closed-loop integrations.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Depth

open Filter Finset Topology Lerch

open Curve Binary OrdinaryMix.Polylog Transport

variable {x : ℂ}

namespace Transport

/-- Exact base point at both ends of the trace. -/
theorem ends (h : Point x) : h.trace.point 0 = x ∧ h.trace.point 1 = x := by
  constructor
  · rw [(h.trace_eq ⟨le_rfl,zero_le_one⟩).eq_of_nhds,z_zero,mul_neg_one,neg_neg]
  · rw [(h.trace_eq ⟨zero_le_one,le_rfl⟩).eq_of_nhds,z_one,mul_neg_one,neg_neg]

/-- For an interior base point the power series converge on the entire loop. -/
theorem disk (h : Point x) (hx : ‖x‖ < 1) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖h.trace.point t‖ < 1 := by
  rcases ht.1.eq_or_lt with hl|hl
  · rwa [← hl,(ends h).1]
  rcases ht.2.eq_or_lt with hu|hu
  · rwa [hu,(ends h).2]
  exact h.interior ⟨hl,hu⟩

/-- The derivative along the actual closed path. -/
theorem path_deriv (h : Point x) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    HasDerivAt h.trace.point (h.trace.point t * dw t) t := by
  rw [← h.derivative ht]
  exact (h.trace.smooth.differentiable (by decide) t).hasDerivAt

/-- Each step up in order is a logarithmic primitive. -/
theorem raise (h : Point x) (hx : ‖x‖ < 1) {c : ℕ → ℂ} (hc : Bounded c) (a : ℕ) :
    Step h Letter.Z (series c a ∘ h.trace.point) (series c (a+1) ∘ h.trace.point) := by
  intro t ht
  have hd := (hc.derivative (disk h hx ht) a).scomp t (path_deriv h ht)
  rw [smul_eq_mul,mul_comm _ (lower _ _ _),← mul_assoc,lower_mul,mul_comm] at hd
  exact hd

/-- One F primitive from the constant function to the first polylogarithm. -/
theorem first (h : Point x) (hx : ‖x‖ < 1) :
    Step h Letter.F (fun _ => 1) (series (fun _ => 1) 1 ∘ h.trace.point) := by
  intro t ht
  have hd := (li_deriv_one (disk h hx ht)).scomp t (path_deriv h ht)
  rw [smul_eq_mul,← div_eq_mul_inv] at hd
  rw [mul_one,show series (fun _ => 1) 1 = fun z => li z 1 from funext (series_one _)]
  exact hd

/-- The second F primitive creates the first outer order of the double sum. -/
theorem second (h : Point x) (hx : ‖x‖ < 1) (b : ℕ) :
    Step h Letter.F (series (fun _ => 1) b ∘ h.trace.point)
      (series (harmonic b) 1 ∘ h.trace.point) := by
  intro t ht
  have hd := (B_deriv_one (disk h hx ht) b).scomp t (path_deriv h ht)
  rw [smul_eq_mul,mul_comm (li _ b),← mul_assoc,← div_eq_mul_inv] at hd
  rw [Function.comp_apply,series_one]
  exact hd

/-- Induct up an entire positive-order family once its zeroth differential
has been identified as a known primitive. -/
theorem family (h : Point x) (hx : ‖x‖ < 1) {c : ℕ → ℂ} (hc : Bounded c)
    {f : ℝ → ℂ} (hf : Known h f) (h₁ : Step h Letter.F f (series c 1 ∘ h.trace.point))
    {a : ℕ} (ha : 0 < a) : Known h (series c a ∘ h.trace.point) := by
  have he (n : ℕ) :
      (series c n ∘ h.trace.point) 1 = (series c n ∘ h.trace.point) 0 := by
    simp only [Function.comp_apply,(ends h).1,(ends h).2]
  induction a,ha using Nat.le_induction with
  | base => exact hf.next h₁ (raise h hx hc 1) (he _)
  | succ a _ ih => exact ih.next (raise h hx hc a) (raise h hx hc (a+1)) (he _)

end Transport

/-- The double sum at any algebraic interior point belongs to the original
curve-period field. The proof uses only regular forms on a smooth affine
line with two points removed, ordinary loops and absolute convergence. -/
theorem B_mem (hx : x ∈ AlgNumbers) (hd : ‖x‖ < 1)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : B x a b ∈ curvePeriodField := by
  by_cases h₀ : x = 0
  · rw [h₀,B_zero]
    exact curvePeriodField.zero_mem
  have h : Point x := ⟨hx,h₀,fun he => hd.ne (by rw [he,norm_one]),hd.le⟩
  have hinner := family h hd bounded_one (Transport.one h) (first h hd) hb
  have houter := family h hd (bounded_harmonic b) hinner (second h hd b) ha
  have hv := houter.endpoint []
  rw [Transport.attach,Function.comp_apply,(ends h).2,series_harmonic] at hv
  exact hv

/-- Prime-reciprocal specialization, including every example B_{p,a,b}. -/
theorem reciprocal_mem {p : ℕ} (hp : 1 < p) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    B (p:ℂ)⁻¹ a b ∈ curvePeriodField :=
  B_mem (inv_mem (natCast_mem _ _)) (norm_reciprocal_lt_one hp) ha hb

end OddZeta.V3.Depth
end

#lint+ docBlameThm
