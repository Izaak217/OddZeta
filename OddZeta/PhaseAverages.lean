module

import Batteries.Tactic.Lint
public import OddZeta.PhaseTruncation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseAverages · v0.3.1

Identification of the rational Taylor vectors with the integrated expectations.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Filter Finset Real Asym Asym.Ray SingleRow
open scoped Topology


variable {f : ℕ → ℝ → ℝ} {w : ℕ → ℝ → ℝ}

/-- Nine centered moments suffice for a fifth-order window. -/
theorem nine (M : Law 1 w) (H : Regular 1 f) (B : ℕ) :
    WindowErr 1 B 5 (fun n e => multiplier 1 e * expect w n (f e) -
      ∑ i ∈ range 9, multiplier 1 e * coefficient 1 f e i * centered 1 w n i) := by
  obtain ⟨T,hT,h⟩ := M.averaged H (B+4)
  rw [show B+4+1 = 5+B by omega] at hT
  have hr := WindowErr.restore (A := 1) (B := B) (d := 5) hT h
  have ht : WindowErr 1 B 5 (fun n e => ∑ i ∈ range (2*B+1),
      multiplier 1 e * coefficient 1 f e (9+i) * centered 1 w n (9+i)) := by
    apply WindowErr.sum _ (fun i n e =>
      multiplier 1 e * coefficient 1 f e (9+i) * centered 1 w n (9+i))
    intro i _
    exact WindowErr.coeff ((M.cost (9+i)).weaken (by omega)) H (9+i)
  apply (hr.plus ht).eq
  intro n _ e
  rw [show 2*(B+4)+2 = 9+(2*B+1) by omega,sum_range_add, mul_sub, mul_add,
    mul_sum, mul_sum]
  simp only [← mul_assoc]
  ring

/-- Taylor vectors for the test and its derivative. -/
def avg5 (r : ℚ) (e a : ℕ) : Five :=
  ∑ i ∈ range 9, (valueJet r e (i+a) / (i.factorial:ℚ)) • moment5 i

/-- Evaluation commutes with finite summation. -/
theorem val5_sum (r : ℚ) (e a n : ℕ) :
    val5 (avg5 r e a) n =
      ∑ i ∈ range 9, (valueJet r e (i+a):ℝ) / i.factorial * val5 (moment5 i) n := by
  unfold avg5 val5
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Rat.cast_sum,Rat.cast_mul,
    Rat.cast_div,Rat.cast_natCast,Finset.sum_mul,←sum_add_distrib]
  exact sum_congr rfl (by intros; ring)

/-- Truncation of both the moments and the centre is uniform at each fixed order. -/
theorem moment_term (M : Law 1 w) (B a i : ℕ) :
    WindowErr 1 B 5 (fun n e => shiftedJet 1 e 4 (i+a) / i.factorial * centered 1 w n i -
      (valueJet (centre n) e (i+a):ℝ) / i.factorial * val5 (moment5 i) n) := by
  have hm := moment5_valid M i
  unfold Valid at hm
  have h1 := mul_err (jet_poly B (i+a)) (lift_err hm B)
  have h2 := mul_err (jet_error B (i+a)) (lift_err ((M.cost i).weaken (Nat.zero_le _)) B)
  apply ((h1.minus h2).scale ((i.factorial:ℝ)⁻¹)).eq
  intro n _ e
  simp only [div_eq_mul_inv]
  ring

/-- The finite rational expectation differs by a fifth-order error on the window. -/
theorem average (M : Law 1 w) (H : Regular 1 f) (B a : ℕ)
    (hh : ∀ e i, multiplier 1 e * coefficient 1 f e i =
      shiftedJet 1 e 4 (i+a) / i.factorial) :
    WindowErr 1 B 5 (fun n e => multiplier 1 e * expect w n (f e) -
      val5 (avg5 (centre n) e a) n) := by
  have ht := WindowErr.sum (range 9) _ (fun i _ => moment_term M B a i)
  apply ((nine M H B).plus ht).eq
  intro n _ e
  simp only [hh,sum_sub_distrib,val5_sum]
  ring

/-- The vector coefficients obey a polynomial delay bound, independently of the row. -/
theorem average_poly (B a : ℕ) (j : Fin 5) :
    WindowErr 1 B 0 (fun n e => (avg5 (centre n) e a j:ℝ)) := by
  have ht := WindowErr.sum (range 9) _
    (fun i _ => (jet_poly B (i+a)).scale ((moment5 i j:ℝ) / i.factorial))
  apply ht.eq
  intro n _ e
  simp only [avg5,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Rat.cast_sum,Rat.cast_mul,
    Rat.cast_div,Rat.cast_natCast]
  exact sum_congr rfl (by intros; ring)

end OddZeta.Search.Phase
end

#lint+ docBlameThm
