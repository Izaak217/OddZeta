module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowPrimitives
public import OddZeta.SingleRowFourth
/-! # OddZeta.SingleRowMoments · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Asym Asym.Ray

set_option maxHeartbeats 800000 in
/-- The endpoint expansions are cubic polynomials in the small parameter,
apart from the fourth-order closed right endpoint when d=4. -/
theorem endpoint_fourth {A d : ℕ} (hA : 0 < A) (hd : 1 ≤ d) (hd' : d ≤ 4) :
    Fourth (endpointsSum A d) := by
  let a : ℝ := 1/A
  let b : ℝ := 1/((A:ℝ)+1)
  have ha : (A:ℝ) ≠ 0 := by positivity
  have hb : (A:ℝ)+1 ≠ 0 := by positivity
  rcases (show d=1 ∨ d=2 ∨ d=3 ∨ d=4 by omega) with rfl | rfl | rfl | rfl
  · refine ⟨log ((A:ℝ)+1)-log A,(a+b)/2,(a^2-b^2)/12,0,(Err.zero 4).eq ?_⟩
    intro n hn
    have hp : (n:ℝ) ≠ 0 := by positivity
    simp only [eps,a,b,endpointsSum,anti,log_mul hb hp,log_mul ha hp]
    field_simp
    ring
  · refine ⟨0,a-b,(a^2+b^2)/2,(a^3-b^3)/6,(Err.zero 4).eq ?_⟩
    intro n hn
    simp only [eps,a,b,endpointsSum,anti]
    field_simp
    ring
  · refine ⟨0,0,(a^2-b^2)/2,(a^3+b^3)/2,(Err.zero 4).eq ?_⟩
    intro n hn
    simp only [eps,a,b,endpointsSum,anti]
    field_simp
    ring
  · refine ⟨0,0,0,(a^3-b^3)/3,((Err.basic 4).scale (b^4)).eq ?_⟩
    intro n hn
    simp only [eps,a,b,endpointsSum,anti]
    field_simp
    ring

/-- Every fixed cumulant has a cubic expansion. Higher cumulants are
absorbed directly into the fourth-order error. -/
theorem cumulant_fourth {A : ℕ} (hA : 0 < A) (j : ℕ) :
    Fourth (fun n => Ray.cumulant A n j) := by
  rcases lt_or_ge j 4 with hj | hj
  · have h1 := harmonic_fourth (d:=j+1) hA (by omega) (by omega)
    have h2 := endpoint_fourth (d:=j+1) hA (by omega) (by omega)
    have hh : Fourth (fun n => Ray.harmonic A n (j+1)) :=
      ((Fourth.of_err h1).plus h2).eq (by intros; ring)
    exact ((hh.scale (4*j.factorial)).plus (Fourth.const (-(if j=0 then point A else 0)))).eq
      (by intros; rw [Ray.cumulant,sub_eq_add_neg])
  exact Fourth.of_err ((Ray.cumulant_bound hA j (by omega)).weaken hj)

/-- The recurrence transfers a cubic expansion to each centered moment
without requiring a symbolic expansion of its higher coefficients. -/
theorem moment_fourth {A : ℕ} {w : ℕ → ℝ → ℝ} (M : Law A w) (d : ℕ) :
    Fourth (fun n => centered A w n d) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    cases d with
    | zero => exact (Fourth.const 1).eq (fun n hn => (M.mass n hn).symm)
    | succ k =>
      let b := fun j n => (k.choose j:ℝ) * Ray.cumulant A n j * centered A w n (k-j)
      have hb (j : ℕ) (_ : j ∈ range (k+1)) : Fourth (b j) :=
        ((cumulant_fourth M.pos j).scale (k.choose j)).times (ih (k-j) (by omega))
      exact (Fourth.sum _ b hb).eq (fun n hn => (M.recurrence n hn k).symm)

/-- At a fixed delay the integrated Taylor estimate gains the extra
order needed for the integer chord comparison. -/
theorem expect_fourth {A : ℕ} {w : ℕ → ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (M : Law A w) (H : Regular A f) (e : ℕ) :
    Fourth (fun n => expect w n (f e)) := by
  obtain ⟨T,hT,h⟩ := M.averaged H 3
  let b := fun i n => coefficient A f e i * centered A w n i
  have hh : Fourth (fun n => ∑ i ∈ range (2*3+2), b i n) :=
    Fourth.sum _ b (fun i _ => (moment_fourth M i).scale _)
  have ht : Err 4 (fun n => expect w n (f e) - ∑ i ∈ range (2*3+2), b i n) :=
    (hT.scale ((1+(e:ℝ))^(2*3+3))).dom (fun n hn => h n hn e)
  exact ((Fourth.of_err ht).plus hh).eq (by intros; ring)

end OddZeta.SingleRow

#lint+ docBlameThm

