module

import Batteries.Tactic.Lint
public import OddZeta.PhaseSums
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
public import Mathlib.LinearAlgebra.Matrix.Notation
/-! # OddZeta.PhaseTuple · v0.3.1

Executable rational Taylor vectors of length five and their error calculus.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Filter Finset Real Asym Asym.Ray SingleRow
open scoped Topology


/-- Coefficients in ascending order of the reciprocal row number. -/
abbrev Five := Fin 5 → ℚ

/-- Real evaluation of a rational vector. -/
def val5 (p : Five) (n : ℕ) : ℝ :=
  p 0 + (p 1:ℝ)*eps n + (p 2:ℝ)*eps n^2 + (p 3:ℝ)*eps n^3 + (p 4:ℝ)*eps n^4

/-- An explicit expansion with fifth-order remainder. -/
def Valid (p : Five) (f : ℕ → ℝ) : Prop :=
  Err 5 (fun n => f n - val5 p n)

/-- Convolution, discarding the terms of degree five and above. -/
def conv5 (p q : Five) : Five :=
  ![p 0*q 0,p 0*q 1+p 1*q 0,p 0*q 2+p 1*q 1+p 2*q 0,
    p 0*q 3+p 1*q 2+p 2*q 1+p 3*q 0,
    p 0*q 4+p 1*q 3+p 2*q 2+p 3*q 1+p 4*q 0]

namespace Valid
variable {p q : Five} {f g : ℕ → ℝ}

/-- The discarded polynomial is bounded at infinity. -/
theorem bounded_poly (p : Five) : Err 0 (val5 p) := by
  have e (i : ℕ) (j : Fin 5) := ((Err.basic i).scale (p j)).weaken (Nat.zero_le _)
  exact (((((Err.const (p 0)).plus (e 1 1)).plus (e 2 2)).plus (e 3 3)).plus
    (e 4 4)).eq (by intros; unfold val5; ring)

/-- An asymptotic expansion gives bounded values. -/
theorem bounded (h : Valid p f) : Err 0 f := by
  unfold Valid at h
  exact ((h.weaken (Nat.zero_le _)).plus (bounded_poly p)).eq (by intros; ring)

/-- Rational scaling preserves an expansion. -/
theorem scale (h : Valid p f) (a : ℚ) : Valid (a • p) (fun n => (a:ℝ)*f n) := by
  unfold Valid at *
  apply (h.scale a).eq
  intro n hn
  simp [val5]
  ring

/-- Add coefficient vectors. -/
theorem add (h : Valid p f) (r : Valid q g) : Valid (p+q) (fun n => f n+g n) := by
  unfold Valid at *
  apply (h.plus r).eq
  intro n hn
  simp [val5]
  ring

/-- Sum a finite family of coefficient vectors. -/
theorem sum {ι : Type} (s : Finset ι) (u : ι → Five) (v : ι → ℕ → ℝ)
    (h : ∀ i ∈ s, Valid (u i) (v i)) :
    Valid (∑ i ∈ s, u i) (fun n => ∑ i ∈ s, v i n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold Valid
    apply (Err.zero 5).eq
    simp [val5]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

set_option maxHeartbeats 850000 in
/-- The four terms thrown away by convolution contribute only to the remainder. -/
theorem product (h : Valid p f) (r : Valid q g) :
    Valid (conv5 p q) (fun n => f n*g n) := by
  have hg := r.bounded
  unfold Valid at *
  have h5 := (Err.basic 5).scale
    ((p 1:ℝ)*q 4+(p 2:ℝ)*q 3+(p 3:ℝ)*q 2+(p 4:ℝ)*q 1)
  have h6 := ((Err.basic 6).scale
    ((p 2:ℝ)*q 4+(p 3:ℝ)*q 3+(p 4:ℝ)*q 2)).weaken (by decide : 5 ≤ 6)
  have h7 := ((Err.basic 7).scale ((p 3:ℝ)*q 4+(p 4:ℝ)*q 3)).weaken (by decide : 5 ≤ 7)
  have h8 := ((Err.basic 8).scale ((p 4:ℝ)*q 4)).weaken (by decide : 5 ≤ 8)
  refine ((((((h.times hg).plus ((bounded_poly p).times r)).plus h5).plus h6).plus h7).plus h8).eq ?_
  intro n _
  norm_num [val5,conv5]
  ring

end Valid

end OddZeta.Search.Phase
end

#lint+ docBlameThm
