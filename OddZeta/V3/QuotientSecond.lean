module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientTailoredUpper
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientSecond · v3.0.0

In weight two the stronger finiteness assertion does not follow
from the uniform width obstruction. At step one and on a whole
residue class of origins one multiplier attains width d+3.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window

open Polynomial Finset Filter Topology EulerWindow

variable {E : Subfield ℂ}

/-- Rational linear combinations of two visible observables are visible. -/
theorem Visible.mix {x y : ℕ → ℚ} (hx : Visible E x) (hy : Visible E y) (a b : ℚ) :
    Visible E fun M => a * x M + b * y M := by
  obtain ⟨u,hu,h₁⟩ := hx
  obtain ⟨v,hv,h₂⟩ := hy
  refine ⟨(a : ℂ) * u + (b : ℂ) * v,
    E.add_mem (E.mul_mem (SubfieldClass.ratCast_mem E _) hu)
      (E.mul_mem (SubfieldClass.ratCast_mem E _) hv), ?_⟩
  simpa only [Rat.cast_add, Rat.cast_mul] using
    (h₁.const_mul (a : ℂ)).add (h₂.const_mul (b : ℂ))

/-- The translated beta row of weight one for a weight-two input. -/
theorem second_move (n : ℕ) (v : Coord 2 → ℚ) :
    move 2 n v (0,1) = (-1:ℚ)^(n/2) * (v (turn n 0,1) - n * v (turn n 0,0)) := by
  rw [move_apply, Fin.sum_univ_two]
  simp only [phase, Fin.val_zero, Fin.val_one, or_true, ite_true, mul_one,
    bin, Nat.choose_zero_right, Nat.choose_self, Nat.cast_one,
    Nat.sub_zero, tsub_self, pow_one, pow_zero]
  ring

/-- At origins 4m, the three rows are two distinct even translations
and one odd translation. -/
theorem second_rows (m : ℕ) (v : Coord 2 → ℚ) :
    move 2 (4*m+0) v (0,1) = v (0,1) - (4*m:ℚ) * v (0,0) ∧
    move 2 (4*m+1) v (0,1) = v (1,1) - (4*m+1:ℚ) * v (1,0) ∧
    move 2 (4*m+2) v (0,1) = (4*m+2:ℚ) * v (0,0) - v (0,1) := by
  simp only [second_move, turn,
    show (4*m+0)%2 = 0 by omega, show (4*m+1)%2 ≠ 0 by omega,
    show (4*m+2)%2 = 0 by omega, ite_false, ite_true, zero_add,
    show (4*m+0)/2 = 2*m by omega, show (4*m+1)/2 = 2*m by omega,
    show (4*m+2)/2 = 2*m+1 by omega, pow_succ, pow_mul]
  push_cast
  exact ⟨by ring,by ring,by ring⟩

/-- Three visible rows first give the two beta slots. Having obtained
pi we know the critical eta value and can read the last slot. -/
theorem second_visible (m : ℕ)
    (hv : ∀ j ≤ 2, Visible E fun M => move 2 (4*m+j) (slots 2 M) (0,1)) :
    (Real.pi : ℂ) ∈ E ∧ ∀ i, circleLimit 2 i ∈ E := by
  have h₀ := hv 0 (by decide)
  have h₁ := hv 1 (by decide)
  have h₂ := hv 2 (by decide)
  have h00 : Visible E fun M => slots 2 M (0,0) := by
    convert h₀.mix h₂ (1/2) (1/2) using 1
    funext M
    rw [(second_rows m _).1, (second_rows m _).2.2]
    ring
  have h01 : Visible E fun M => slots 2 M (0,1) := by
    convert h₀.mix h00 1 (4*m) using 1
    funext M
    rw [(second_rows m _).1]
    ring
  have hp : (Real.pi : ℂ) ∈ E := by
    apply measured_pi (s := 2) (h := 1) (μ := 0) (κ := 1) (by decide) one_ne_zero
    simp only [measured_zero, one_mul]
    exact h01
  have h10 : Visible E fun M => slots 2 M (1,0) := by
    have hi := critical_visible hp ((1,0) : Coord 2)
    simpa only [critical, LinearMap.pi_apply, LinearMap.proj_apply, Fin.val_zero, Fin.val_one,
      show (2-1-0)%2 = 1 by decide, ite_true] using hi
  have h11 : Visible E fun M => slots 2 M (1,1) := by
    convert h₁.mix h10 1 (4*m+1) using 1
    funext M
    rw [(second_rows m _).2.1]
    ring
  refine ⟨hp,fun ⟨i,j⟩ => ?_⟩
  fin_cases i <;> fin_cases j
  · exact h00.mem (slots_tendsto 2 _)
  · exact h01.mem (slots_tendsto 2 _)
  · exact h10.mem (slots_tendsto 2 _)
  · exact h11.mem (slots_tendsto 2 _)


end OddZeta.V3.Quotient.Window

#lint+ docBlameThm
