module

import Batteries.Tactic.Lint
public import OddZeta.PhaseBisectConvergents
public import OddZeta.PhaseBisectBits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseBisectReach · v0.3.1

Bit bounds at every reachable intermediate state of the continued-fraction loop.
-/

@[expose] public section

section
namespace OddZeta.Search.Phase.Bisect

open Finset

/-- Every state reachable by taking any finite number of legal Euclidean steps. -/
inductive Reachable (X : ℕ) (x : ℚ) : State → Prop
  /-- Exact initialization. -/
  | initial : Reachable X x (start x)
  /-- The stopping comparison must fail before the algorithm takes a step. -/
  | step {w : State} : Reachable X x w → ¬ w.r ≤ 1/(X:ℚ) → Reachable X x (advance w)

namespace Reachable

variable {X k : ℕ} {x : ℚ} {w : State}

/-- The recursive procedure only follows these legal edges. -/
theorem result (hw : Reachable X x w) (d : ℕ) : Reachable X x (run X d w).1 := by
  induction d generalizing w with
  | zero => exact hw
  | succ d ih =>
    rw [run]
    by_cases ht : w.r ≤ 1/(X:ℚ)
    · rw [ite_eq_left ht]
      exact hw
    rw [ite_eq_right ht]
    by_cases hv : (advance w).r ≤ 1/(X:ℚ)
    · simp only [ite_eq_left hv]
      exact hw.step ht
    simp only [ite_eq_right hv]
    exact ih ((hw.step ht).step hv)

/-- Error invariant and denominator bound at every state, not just the last. -/
theorem good (hw : Reachable X x w) (hX : 0 < X) : Good x w ∧ w.q ≤ X := by
  induction hw with
  | initial => exact ⟨start_good x,hX⟩
  | step _ ht ih =>
    obtain ⟨hg,hu,_⟩ := advance_bound ih.1 hX ht
    exact ⟨hg,hu⟩

/-- A continued-fraction quotient on a legal edge is bounded by X. -/
theorem quotient_le (hw : Reachable X x w) (hX : 0 < X) (ht : ¬ w.r ≤ 1/(X:ℚ)) :
    quotient w ≤ X := by
  have h := ((hw.step ht).good hX).2
  exact (Nat.le_mul_of_pos_right _ (hw.good hX).1.pos).trans
    ((Nat.le_add_left _ _).trans h)

/-- Reduction of an integer linear residual preserves divisibility by the original
denominator. The absolute value causes no further denominator cost. -/
theorem residual_den (x : ℚ) (q : ℕ) (a : ℤ) : (|q*x-a|).den ∣ x.den := by
  have hd : ((q:ℚ)*x-a).den ∣ x.den := by
    rw [Rat.sub_intCast_den]
    simpa using Rat.mul_den_dvd (q:ℚ) x
  rcases le_total 0 ((q:ℚ)*x-a) with hp|hp
  · rwa [abs_of_nonneg hp]
  · rwa [abs_of_nonpos hp,Rat.neg_den]

/-- Both integer numerators are controlled by the input magnitude and X. -/
theorem column_bound (hx : Short k x) {q : ℕ} {a : ℤ}
    (hu : q ≤ 2^k) (hr : |q*x-a| ≤ 1) : |(a:ℚ)| ≤ 2^(k+k+1) := by
  have ht := mul_le_mul (show (q:ℚ) ≤ 2^k by exact_mod_cast hu)
    hx.size (abs_nonneg _) (by positivity)
  have hs := abs_sub_le (a:ℚ) (q*x) 0
  rw [sub_zero,sub_zero,abs_sub_comm,abs_mul,abs_of_nonneg (Nat.cast_nonneg q : (0:ℚ) ≤ q)] at hs
  have hpos : (1:ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
  rw [pow_succ,pow_add]
  nlinarith only [ht,hs,hr,hpos]

/-- Linear dyadic exponents for both convergents and both reduced residuals.
The residual denominators even divide the input denominator. -/
theorem bits (hw : Reachable X x w) (hX : 0 < X) (hX' : X ≤ 2^k) (hx : Short k x) :
    w.q ≤ 2^k ∧ w.p ≤ 2^k ∧ |(w.a:ℚ)| ≤ 2^(k+k+1) ∧ |(w.b:ℚ)| ≤ 2^(k+k+1) ∧
    Short k w.r ∧ Short k w.s ∧ w.r.den ∣ x.den ∧ w.s.den ∣ x.den := by
  obtain ⟨h,hu⟩ := hw.good hX
  obtain ⟨σ,hσ,h₁,h₂⟩ := h.sign
  have hs := h.nonneg.trans h.order
  have hr' : |w.q*x-w.a| = w.r := by rw [h₁,abs_mul,hσ,one_mul,abs_of_nonneg h.nonneg]
  have hs' : |w.p*x-w.b| = w.s := by rw [h₂,abs_mul,abs_neg,hσ,one_mul,abs_of_nonneg hs]
  have hsu : w.s ≤ 1 := by
    have h₃ := le_mul_of_one_le_left hs (show (1:ℚ) ≤ w.q by exact_mod_cast h.pos)
    have h₄ := mul_nonneg (Nat.cast_nonneg w.p) h.nonneg
    linarith only [h.area,h₃,h₄]
  have hru := h.order.trans hsu
  have hrden : w.r.den ∣ x.den := by rw [← hr']; exact residual_den ..
  have hsden : w.s.den ∣ x.den := by rw [← hs']; exact residual_den ..
  have hq := hu.trans hX'
  have hp := h.grows.trans hq
  have hpos : (1:ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
  exact ⟨hq,hp,column_bound hx hq (hr'.le.trans hru),column_bound hx hp (hs'.le.trans hsu),
    ⟨(abs_of_nonneg h.nonneg).le.trans (hru.trans hpos),
      (Nat.le_of_dvd x.den_pos hrden).trans hx.den⟩,
    ⟨(abs_of_nonneg hs).le.trans (hsu.trans hpos),
      (Nat.le_of_dvd x.den_pos hsden).trans hx.den⟩,hrden,hsden⟩

end Reachable

end OddZeta.Search.Phase.Bisect
end

#lint+ docBlameThm
