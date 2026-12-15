module

import Batteries.Tactic.Lint
public import OddZeta.PhaseBisectParts
public import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseBisectSolve · v0.3.1

An executable exact sign solver for polynomial sequences on integer intervals.
-/

@[expose] public section

section
namespace OddZeta.Search.Phase.Bisect

open Finset

/-- List all nonempty segments on which the supplied rational function
is nonpositive. The input interval is half-open. -/
def solve (d : ℕ) (f : ℕ → ℚ) (lo hi : ℕ) : List Segment :=
  (parts d f (lo,max lo hi) (fuel lo hi)).filter fun s =>
    decide (s.1 < s.2 ∧ f s.1 ≤ 0)

/-- No output interval is empty or reversed. -/
theorem solve_nondegenerate {d lo hi : ℕ} {f : ℕ → ℚ} {s : Segment}
    (hs : s ∈ solve d f lo hi) : s.1 < s.2 :=
  (of_decide_eq_true (List.mem_filter.mp hs).2).1

/-- A bound independent of both the interval length and coefficient heights. -/
theorem solve_length (d : ℕ) (f : ℕ → ℚ) (lo hi : ℕ) :
    (solve d f lo hi).length ≤ 2^d :=
  (List.length_filter_le _ _).trans_eq (parts_length _ _ _ _)

/-- Exact soundness and completeness of the executable list on all endpoints. -/
theorem solve_spec {d : ℕ} {f : ℕ → ℚ} (h : Degree d f) (lo hi i : ℕ) :
    (∃ s ∈ solve d f lo hi, Inside s i) ↔ lo ≤ i ∧ i < hi ∧ f i ≤ 0 := by
  have hu := fuel_bound lo hi
  have hp := partition h (s:=(lo,max lo hi)) (q:=fuel lo hi) (le_max_left _ _)
    (by dsimp;omega)
  constructor
  · rintro ⟨s,hs,hi'⟩
    obtain ⟨ht,he⟩ := List.mem_filter.mp hs
    obtain ⟨hne,hf⟩ := of_decide_eq_true he
    have hb := (hp.cover i).mp ⟨s,ht,hi'⟩
    change lo ≤ i ∧ i < max lo hi at hb
    exact ⟨hb.1,by omega,(hp.uniform s ht s.1 i ⟨le_rfl,hne⟩ hi').mp hf⟩
  · rintro ⟨hl,hr,hf⟩
    obtain ⟨s,hs,hi'⟩ := (hp.cover i).mpr ⟨hl,hr.trans_le (le_max_right _ _)⟩
    have hne := lt_of_le_of_lt hi'.1 hi'.2
    have hw := (hp.uniform s hs s.1 i ⟨le_rfl,hne⟩ hi').mpr hf
    exact ⟨s,List.mem_filter.mpr ⟨hs,decide_eq_true ⟨hne,hw⟩⟩,hi'⟩

/-- Iterating forward differences commutes with restriction to the natural points. -/
theorem delta_restrict (g : ℚ → ℚ) (d i : ℕ) :
    (delta^[d] (fun n => g n)) i = ((fwdDiff (1:ℚ))^[d] g) i := by
  induction d generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',delta,fwdDiff,ih,ih]
    push_cast
    rfl

/-- Any evaluation procedure for a polynomial of bounded degree
satisfies the input hypothesis, including the zero polynomial. -/
theorem polynomial_degree {d : ℕ} {f : ℕ → ℚ} (P : Polynomial ℚ)
    (hp : P.natDegree ≤ d) (hf : ∀ n : ℕ, f n = P.eval (n:ℚ)) : Degree d f := by
  unfold Degree
  rw [funext hf]
  funext i
  rw [delta_restrict P.eval,Polynomial.fwdDiff_iter_eq_zero_of_degree_lt
    (show P.natDegree < d+1 from Nat.lt_succ_of_le hp)]
  rfl

/-- Polynomial sign test on the inclusive interval from a through b.
For a greater than b the output contains no points. -/
theorem solve_polynomial {d : ℕ} {f : ℕ → ℚ} (P : Polynomial ℚ)
    (hp : P.natDegree ≤ d) (hf : ∀ n : ℕ, f n = P.eval (n:ℚ)) (a b i : ℕ) :
    (∃ s ∈ solve d f a (b+1), Inside s i) ↔ a ≤ i ∧ i ≤ b ∧ P.eval (i:ℚ) ≤ 0 := by
  rw [solve_spec (polynomial_degree P hp hf),Nat.lt_succ_iff,hf]

end OddZeta.Search.Phase.Bisect
end

#lint+ docBlameThm
