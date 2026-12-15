module

import Batteries.Tactic.Lint
public import OddZeta.PhaseTuple
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseCumulants · v0.3.1

Five exact rational coefficients of every centered moment on the diagonal.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Filter Finset Real Asym Asym.Ray SingleRow
open scoped Topology


/-- The first five centered cumulants, modulo the fifth power of 1/n. -/
def cum5 : ℕ → Five
  | 0 => ![0,3,1/4,0,-1/32]
  | 1 => ![0,2,5/2,7/12,0]
  | 2 => ![0,0,3,9/2,15/8]
  | 3 => ![0,0,0,7,51/4]
  | 4 => ![0,0,0,0,45/2]
  | _ => 0

set_option maxHeartbeats 1500000 in
/-- Cumulant coefficients follow by evaluating the rational primitives. -/
theorem cum5_valid (j : ℕ) : Valid (cum5 j) (fun n => Ray.cumulant 1 n j) := by
  by_cases hj : j < 5
  · have h := (harmonic5 (A:=1) (by decide) (d:=j+1) (by omega) (by omega)).scale
        (4*(j.factorial:ℝ))
    let c := if j=4 then (3:ℝ) else 0
    unfold Valid
    apply (h.plus ((Err.basic 5).scale c)).eq
    intro n hn
    have hp : (n:ℝ) ≠ 0 := by positivity
    have hq : (2:ℝ) ≠ 0 := by norm_num
    unfold c
    interval_cases j <;>
      norm_num [cum5,val5,eps,Ray.cumulant,point,endpoints5,primitive5,log_mul hq hp,
        Nat.factorial] <;> ring
  unfold Valid
  apply ((Ray.cumulant_bound (A:=1) (by decide) j (by omega)).weaken
    (by omega : 5 ≤ j)).eq
  intro n _
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ j by omega)
  rw [Nat.add_comm]
  simp [cum5,val5]

/-- Executable centered-moment recurrence truncated coefficient by coefficient. -/
def moment5 : ℕ → Five
  | 0 => ![1,0,0,0,0]
  | k+1 => ∑ j ∈ range (k+1), conv5 ((k.choose j:ℚ) • cum5 j) (moment5 (k-j))
termination_by d => d
decreasing_by omega

/-- The coefficient recurrence gives the expansion with a proved fifth-order error. -/
theorem moment5_valid {w : ℕ → ℝ → ℝ} (M : Law 1 w) (i : ℕ) :
    Valid (moment5 i) (fun n => centered 1 w n i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero =>
      unfold Valid
      apply (Err.zero 5).eq
      intro n hn
      simp [moment5,val5,M.mass n hn]
    | succ k =>
      rw [moment5]
      have h := Valid.sum (range (k+1))
        (fun j => conv5 ((k.choose j:ℚ) • cum5 j) (moment5 (k-j)))
        (fun j n => ((k.choose j:ℚ):ℝ) * Ray.cumulant 1 n j * centered 1 w n (k-j))
        (fun j _ => ((cum5_valid j).scale _).product (ih (k-j) (by omega)))
      unfold Valid at *
      apply h.eq
      intro n hn
      simp only [M.recurrence n hn k, Rat.cast_natCast]

/-- Read one saved coefficient vector. The zero fallback lies outside
the range used in the recurrence. -/
def savedMoment (t : Array (Vector ℚ 5)) (i : ℕ) : Five :=
  fun j => ((t[i]?).getD (Vector.replicate 5 0))[j.val]

/-- The unchanged centered-moment recursion, with earlier rows read
from the finite table. -/
def nextMoment (t : Array (Vector ℚ 5)) : ℕ → Five
  | 0 => ![1,0,0,0,0]
  | k+1 => ∑ j ∈ range (k+1), conv5 ((k.choose j:ℚ) • cum5 j) (savedMoment t (k-j))

/-- Compute each coefficient of each row once. -/
def momentTable : ℕ → Array (Vector ℚ 5)
  | 0 => #[]
  | n+1 =>
    let t := momentTable n
    t.push (Vector.ofFn (nextMoment t n))

/-- Every populated entry satisfies the original coefficient recurrence. -/
theorem momentTable_spec (n : ℕ) :
    (momentTable n).size = n ∧
    ∀ i < n, savedMoment (momentTable n) i = moment5 i := by
  induction n with
  | zero => simp [momentTable]
  | succ n ih =>
    have hn : nextMoment (momentTable n) n = moment5 n := by
      cases n with
      | zero => rw [nextMoment, moment5]
      | succ k =>
        rw [nextMoment, moment5]
        apply sum_congr rfl
        intro j _
        rw [ih.2 (k-j) (by omega)]
    rw [momentTable, hn]
    refine ⟨by simp [ih.1], ?_⟩
    intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
    · have ht : i < (momentTable n).size := ih.1.symm ▸ h
      rw [← ih.2 i h]
      funext j
      simp only [savedMoment, Array.getElem?_push, ite_eq_right ht.ne]
    · funext j
      simp only [savedMoment, Array.getElem?_push, ih.1, ite_true]
      simp

/-- Implementation used by the rational test. -/
def computedMoment (n : ℕ) : Five :=
  savedMoment (momentTable (n+1)) n

/-- Reuse the same previous moments without changing any coefficient. -/
@[csimp] theorem moment5_compiled : moment5 = computedMoment := by
  funext n
  exact ((momentTable_spec (n+1)).2 n (Nat.lt_succ_self n)).symm

end OddZeta.Search.Phase
end

#lint+ docBlameThm
