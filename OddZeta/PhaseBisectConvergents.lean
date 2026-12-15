module

import Batteries.Tactic.Lint
public import OddZeta.PhaseBisectState
public import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseBisectConvergents · v0.3.1

A bounded number of exact continued-fraction steps produces an admissible rational.
-/

@[expose] public section

section
namespace OddZeta.Search.Phase.Bisect

open Finset

variable {X : ℕ} {x : ℚ} {w : State}

/-- The alternating determinant certificate implies coprimality over the integers. -/
theorem Good.coprime (h : Good x w) : IsCoprime w.a (w.q:ℤ) := by
  obtain ⟨σ,hσ,h₁,h₂⟩ := h.sign
  have hd : (w.b:ℚ)*w.q - w.a*w.p = σ := by
    calc
      _ = (w.q*x-w.a)*w.p - (w.p*x-w.b)*w.q := by ring
      _ = σ*((w.q:ℚ)*w.s + w.p*w.r) := by rw [h₁,h₂];ring
      _ = σ := by rw [h.area,mul_one]
  have hh : |w.b*(w.q:ℤ) - w.a*w.p| = 1 := by
    have he : |(w.b:ℚ)*w.q - w.a*w.p| = 1 := hd.symm ▸ hσ
    exact_mod_cast he
  rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp hh with hp | hp
  · exact ⟨-(w.p:ℤ),w.b,by linarith only [hp]⟩
  · exact ⟨(w.p:ℤ),-w.b,by linarith only [hp]⟩

/-- A nonterminal convergent always has a legal successor with denominator below X. -/
theorem advance_bound (h : Good x w) (hx : 0 < X) (ht : ¬ w.r ≤ 1/(X:ℚ)) :
    Good x (advance w) ∧ (advance w).q ≤ X ∧ w.p+w.q ≤ (advance w).q := by
  have hp : (0:ℚ) < X := by positivity
  have hr : 0 < w.r := (one_div_pos.mpr hp).trans (lt_of_not_ge ht)
  have hg := next_good h hr
  have he : ((advance w).q:ℚ)*w.r ≤ 1 := by
    have hl : 0 ≤ ((advance w).p:ℚ)*(advance w).r := mul_nonneg (Nat.cast_nonneg _) hg.nonneg
    exact (le_add_of_nonneg_right hl).trans_eq hg.area
  have hu := (div_lt_iff₀ hp).mp (lt_of_not_ge ht)
  rw [mul_comm] at hu
  exact ⟨hg,Nat.cast_le.mp (le_of_mul_le_mul_right (he.trans hu.le) hr),next_growth h hr⟩

/-- Run at most two Euclidean steps per unit of fuel.
The return value records the actual number of updates. -/
def run (X : ℕ) : ℕ → State → State × ℕ
  | 0, w => (w,0)
  | d+1, w =>
      if w.r ≤ 1/(X:ℚ) then (w,0)
      else
        let v := advance w
        if v.r ≤ 1/(X:ℚ) then (v,1)
        else
          let t := run X d (advance v)
          (t.1,t.2+2)

/-- Depth bound for the executable continued-fraction procedure. -/
theorem run_cost (X d : ℕ) (w : State) : (run X d w).2 ≤ 2*d := by
  induction d generalizing w with
  | zero => simp [run]
  | succ d ih =>
    rw [run]
    split
    · simp
    · dsimp only
      split
      · simp only
        omega
      · simp only
        have := ih (advance (advance w))
        omega

/-- Every two nonterminal steps at least double the denominator, so
the last permitted state necessarily solves the approximation problem. -/
theorem run_spec (hx : 0 < X) (d : ℕ) (h : Good x w) (hw : w.q ≤ X)
    (hd : X ≤ w.q*2^d) :
    Good x (run X d w).1 ∧ (run X d w).1.q ≤ X ∧ (run X d w).1.r ≤ 1/(X:ℚ) := by
  induction d generalizing w with
  | zero =>
    rw [pow_zero,mul_one] at hd
    refine ⟨h,hw,(le_div_iff₀ (by positivity : (0:ℚ) < X)).mpr ?_⟩
    change w.r * (X:ℚ) ≤ 1
    rw [le_antisymm hd hw,mul_comm]
    exact residual_le h
  | succ d ih =>
    rw [run]
    by_cases ht : w.r ≤ 1/(X:ℚ)
    · rw [ite_eq_left ht]
      exact ⟨h,hw,ht⟩
    rw [ite_eq_right ht]
    obtain ⟨hg,hq,h₁⟩ := advance_bound h hx ht
    by_cases hu : (advance w).r ≤ 1/(X:ℚ)
    · simp only [ite_eq_left hu]
      exact ⟨hg,hq,hu⟩
    simp only [ite_eq_right hu]
    obtain ⟨hg',hq',h₂⟩ := advance_bound hg hx hu
    refine ih hg' hq' (hd.trans ?_)
    rw [pow_succ',← mul_assoc]
    apply Nat.mul_le_mul_right
    change w.q+(advance w).q ≤ (advance (advance w)).q at h₂
    omega

/-- Denominator and numerator selected from the executable procedure. -/
def approximate (X : ℕ) (x : ℚ) : ℕ × ℤ :=
  let w := (run X (Nat.clog 2 X) (start x)).1
  (w.q,w.a)

/-- Exact approximation guarantee for all positive X, including X equal to one. -/
theorem approximate_spec (hx : 0 < X) (x : ℚ) :
    let q := (approximate X x).1
    let a := (approximate X x).2
    0 < q ∧ q ≤ X ∧ Nat.Coprime a.natAbs q ∧ |q*x-a| ≤ 1/(X:ℚ) := by
  obtain ⟨hg,hq,hr⟩ := run_spec hx (Nat.clog 2 X) (start_good x) hx (by
    simpa [start] using Nat.le_pow_clog (by decide : 1 < 2) X)
  refine ⟨hg.pos,hq,?_,?_⟩
  · simpa only [approximate,Int.natAbs_natCast] using Int.isCoprime_iff_nat_coprime.mp hg.coprime
  · obtain ⟨σ,hσ,he,_⟩ := hg.sign
    simp only [approximate,he,abs_mul,hσ,one_mul,abs_of_nonneg hg.nonneg]
    exact hr

end OddZeta.Search.Phase.Bisect
end

#lint+ docBlameThm
