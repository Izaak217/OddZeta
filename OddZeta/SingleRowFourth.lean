module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.RaysAsymptotic
/-! # OddZeta.SingleRowFourth · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Asym

/-- Existence of a cubic polynomial in 1/n with O(n⁻⁴) remainder.
Unknown coefficients are harmless until the inverse-linear term is identified. -/
def Fourth (f : ℕ → ℝ) : Prop :=
  ∃ a b c d : ℝ, Err 4 (fun n => f n - (a + b*eps n + c*eps n^2 + d*eps n^3))

namespace Fourth

variable {f g : ℕ → ℝ}

/-- Every fourth-order error has the zero expansion. -/
theorem of_err (h : Err 4 f) : Fourth f := by
  exact ⟨0,0,0,0,h.eq (by intros; ring)⟩

/-- Constant expansions. -/
theorem const (a : ℝ) : Fourth (fun _ => a) :=
  ⟨a,0,0,0,(Err.zero 4).eq (by intros; ring)⟩

/-- Transfer along equality at positive indices. -/
theorem eq (hf : Fourth f) (he : ∀ n : ℕ, 0 < n → f n = g n) : Fourth g := by
  obtain ⟨a,b,c,d,h⟩ := hf
  exact ⟨a,b,c,d,h.eq (by intro n hn; rw [he n hn])⟩

/-- Scalar multiplication preserves the remainder. -/
theorem scale (hf : Fourth f) (t : ℝ) : Fourth (fun n => t*f n) := by
  obtain ⟨a,b,c,d,h⟩ := hf
  exact ⟨t*a,t*b,t*c,t*d,(h.scale t).eq (by intros; ring)⟩

/-- Addition of two expansions. -/
theorem plus (hf : Fourth f) (hg : Fourth g) : Fourth (fun n => f n + g n) := by
  obtain ⟨a,b,c,d,h⟩ := hf
  obtain ⟨x,y,z,t,r⟩ := hg
  exact ⟨a+x,b+y,c+z,d+t,(h.plus r).eq (by intros; ring)⟩

/-- Addition over a fixed finite index set. -/
theorem sum (I : Finset ℕ) (a : ℕ → ℕ → ℝ) (h : ∀ i ∈ I, Fourth (a i)) :
    Fourth (fun n => ∑ i ∈ I, a i n) := by
  induction I using Finset.induction_on with
  | empty => simpa only [sum_empty] using const 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).plus (ih (fun j hj => h j (mem_insert_of_mem hj)))

/-- An expansion is bounded. -/
theorem bounded (hf : Fourth f) : Err 0 f := by
  obtain ⟨a,b,c,d,h⟩ := hf
  have h1 := ((Err.basic 1).scale b).weaken (by decide : 0 ≤ 1)
  have h2 := ((Err.basic 2).scale c).weaken (by decide : 0 ≤ 2)
  have h3 := ((Err.basic 3).scale d).weaken (by decide : 0 ≤ 3)
  exact (((((h.weaken (by decide : 0 ≤ 4)).plus (Err.const a)).plus h1).plus h2).plus h3).eq
    (by intros; ring)

/-- Multiplication with explicit removal of degrees four to six. -/
theorem times (hf : Fourth f) (hg : Fourth g) : Fourth (fun n => f n * g n) := by
  have hfg := hg.bounded
  obtain ⟨a,b,c,d,h⟩ := hf
  obtain ⟨x,y,z,t,r⟩ := hg
  let P := fun n => a+b*eps n+c*eps n^2+d*eps n^3
  have hP : Fourth P := ⟨a,b,c,d,(Err.zero 4).eq (by intros; unfold P; ring)⟩
  have h4 := (Err.basic 4).scale (b*t+c*z+d*y)
  have h5 := ((Err.basic 5).scale (c*t+d*z)).weaken (by decide : 4 ≤ 5)
  have h6 := ((Err.basic 6).scale (d*t)).weaken (by decide : 4 ≤ 6)
  refine ⟨a*x,a*y+b*x,a*z+b*y+c*x,a*t+b*z+c*y+d*x,?_⟩
  refine (((((h.times hfg).plus (hP.bounded.times r)).plus h4).plus h5).plus h6).eq ?_
  intro n _
  unfold P
  ring

end Fourth

end OddZeta.SingleRow

#lint+ docBlameThm

