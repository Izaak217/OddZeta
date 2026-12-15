module

import Batteries.Tactic.Lint
public import OddZeta.PhaseAverages
public import OddZeta.PhaseBisectSignal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseSignal · v0.3.1

The actual five rational coefficients in the phase search.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Filter Finset Real Asym Asym.Ray Kernel
open scoped Topology


/-- Combine the two means and discard the last, order-four, derivative term. -/
def combine (p q : Five) : Bisect.Signal :=
  ⟨(3/2*p 0)/720,(3/2*p 1-q 0)/720,(3/2*p 2-q 1)/720,
    (3/2*p 3-q 2)/720,(3/2*p 4-q 3)/720⟩

/-- All rows on a dyadic block use the same signal. -/
def signal (E e : ℕ) : Bisect.Signal :=
  let r := rationalCenter (4*E)
  combine (avg5 r e 0) (avg5 r e 1)

/-- The rational quantity tested at a given row and delay. -/
def approx (n e : ℕ) : ℚ := (signal (Search.E n) e).value n

/-- The original phase after restoration, in terms of real zeta values. -/
def actual (n e : ℕ) : ℝ := multiplier 1 e * Witness.ray 4 1 n e

/-- Exact scaling, including the sign for odd orders. -/
theorem actual_eq (n e : ℕ) : actual n e =
    (16:ℝ)^e * (-1:ℝ)^n * Search.phase n (n+e) := by
  rw [actual,multiplier_eq (by decide),Witness.ray,Witness.signedGrid_one,Search.phase,
    Q_grid,R7]
  norm_num
  ring

set_option maxHeartbeats 600000 in
/-- The omitted derivative coefficient is the only discrepancy in combining means. -/
theorem combine_eq (p q : Five) {n : ℕ} (hn : 0 < n) :
    (720:ℝ) * ((combine p q).value n:ℝ) =
      (3/2:ℝ)*n*val5 p n - val5 q n + (q 4:ℝ)*eps n^4 := by
  simp [combine,Bisect.Signal.value,val5,eps]
  field_simp
  ring

/-- Restore the kernel using its two expectations, without truncation. -/
theorem actual_formula {n : ℕ} (hn : 0 < n) (e : ℕ) :
    (720:ℝ) * actual n e =
      (3/2:ℝ) * n * (multiplier 1 e * expect (Ray.density 1) n (tilt e (g 4))) -
        multiplier 1 e * expect (Ray.density 1) n (deriv (tilt e (g 4))) := by
  have hA : 0 < (1:ℕ) := by decide
  have hk : 0 < (4:ℕ) := by decide
  have hh := Ray.tilted_mean hA hn hk e
  rw [actual,Ray.ray_eq hA hn]
  rw [show (720:ℝ) = ((4+2).factorial:ℝ) by norm_num [Nat.factorial],
    mul_left_comm,hh,middle]
  push_cast
  ring

/-- The rational phase has fourth-order accuracy uniformly on the window. -/
theorem approx_error (B : ℕ) :
    WindowErr 1 B 4 (fun n e => actual n e - (approx n e:ℝ)) := by
  have hA : 0 < (1:ℕ) := by decide
  have hk : 0 < (4:ℕ) := by decide
  have M := density_law hA
  have h := average M (regular_test hA hk) B 0 (test_coefficient 1 4)
  have g' := average M (regular_deriv hA hk) B 1 (deriv_coefficient 1 4)
  have ho := mul_err (average_poly B 1 4) (lift_err (Err.basic 4) B)
  have hh := ((h.mul_n.scale (3/2)).minus (g'.weaken (by decide : 4 ≤ 5))).minus ho
  apply (hh.scale (1/720)).eq
  intro n hn e
  let p := avg5 (centre n) e 0
  let q := avg5 (centre n) e 1
  have hc : (720:ℝ)*(approx n e:ℝ) =
      3/2*n*val5 p n - val5 q n + (q 4:ℝ)*eps n^4 := combine_eq p q hn
  unfold p q at hc
  linarith only [hc,actual_formula hn e]

end OddZeta.Search.Phase
end

#lint+ docBlameThm
