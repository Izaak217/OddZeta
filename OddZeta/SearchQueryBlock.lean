module

import Batteries.Tactic.Lint
public import OddZeta.SearchQueries
public import OddZeta.SearchFastList
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchQueryBlock · v0.3.1

Uniform explicit row-query budgets on the whole dyadic denominator search.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

namespace Queries

/-- Reserve three exact queries for validating each parity output, even
when an early rejection or duplication would save a query. -/
def inversion (b : Box) (x y : ℚ) : Finset (ℕ × ℕ) × ℕ :=
  let v := trial b x y 0
  let w := trial b x y 1
  let z := ({v.1,w.1} : Finset (ℕ × ℕ)).filter fun t =>
    (decide (b.Inside t.1 t.2 ∧ t.1 ≤ t.2 ∧ t.2 < 3*t.1) && belowMod t.1 t.2) = true ∧
      row 0 t.1 t.2 = x ∧ row 1 t.1 t.2 = y
  (z,v.2+w.2+6)

/-- The nested search and the two checks are charged even for bad inputs. -/
theorem inversion_spec (b : Box) (x y : ℚ) :
    (inversion b x y).1 = b.invertMod x y ∧
      (inversion b x y).2 ≤ 2*(outer b*(inner b+4) + inner b) + 6 := by
  have h := trial_spec b x y 0
  have h' := trial_spec b x y 1
  simp only [inversion, Box.invertMod, h.1, h'.1, true_and]
  omega

/-- Reserve one corner evaluation for the digits and four for both
target rows. Reusing the normalized kernel would reduce this budget. -/
def box (b : Box) : Finset (ℕ × ℕ) × ℕ :=
  match b.fastDigits with
  | none => (∅,1)
  | some (x,y) =>
    let q := inversion b (b.third x) (b.fourth x y)
    (q.1,q.2+5)

/-- The instrumented box returns the same list, at uniformly bounded cost. -/
theorem box_spec (b : Box) :
    (box b).1 = b.pointsMod ∧
      (box b).2 ≤ 2*(outer b*(inner b+4) + inner b) + 11 := by
  rw [box, Box.pointsMod]
  cases b.fastDigits with
  | none => exact ⟨rfl,by dsimp; omega⟩
  | some v =>
    obtain ⟨x,y⟩ := v
    have ht := inversion_spec b (b.third x) (b.fourth x y)
    exact ⟨ht.1,(Nat.add_le_add_right ht.2 5).trans_eq (by ring)⟩

/-- Every dyadic tile permits both bisections within the ceiling of
the binary logarithm of X. -/
theorem log_depth {X : ℕ} (hx : 0 < X) (i j : ℕ) :
    outer (tile X i j) ≤ E X ∧ inner (tile X i j) ≤ E X := by
  have hs : side X ≤ X := max_le hx (Nat.div_le_self _ _)
  have hh := side_pos X
  constructor
  · apply Nat.clog_mono_right 2
    simp only [tile]
    omega
  · apply Nat.clog_mono_right 2
    simp only [tile]
    omega

/-- The explicit quadratic bound on every tile includes both parity
searches and all row queries in their validation. -/
theorem box_bound {X : ℕ} (hx : 1 < X) (i j : ℕ) :
    (box (tile X i j)).2 ≤ 23*(E X)^2 := by
  obtain ⟨ho,hi⟩ := log_depth (by omega : 0 < X) i j
  have h := Nat.add_le_add (Nat.mul_le_mul ho (Nat.add_le_add_right hi 4)) hi
  have he : 0 < E X := Nat.clog_pos (by decide) hx
  exact (box_spec _).2.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 11).trans
    (by nlinarith))

/-- Store both the list and the budget exactly once at each tile index. -/
def entry (X : ℕ) (z : ℕ × ℕ) : (ℕ × ℕ) × Finset (ℕ × ℕ) × ℕ :=
  (z,box (tile X z.1 z.2))

/-- Return the clipped union and the sum of all query budgets. -/
def block (X : ℕ) : Finset (ℕ × ℕ) × ℕ :=
  let t := (indices X).image (entry X)
  ((t.biUnion fun z => z.2.1).filter (fun a => X ≤ a.1 ∧ a.1 < 2*X), ∑ z ∈ t, z.2.2)

/-- The returned list is unchanged, and the whole block uses at most
460 times the sixth power of the ceiling binary logarithm in row queries. -/
theorem block_spec {X : ℕ} (hx : 1 < X) :
    (block X).1 = listMod X ∧ (block X).2 ≤ 460*(E X)^6 := by
  constructor
  · have h : ∀ b : Box, (box b).1 = b.pointsMod := fun b => (box_spec b).1
    simp only [block, listMod, image_biUnion, entry, h]
  · have hi : Set.InjOn (entry X) (indices X : Set (ℕ × ℕ)) := by
      intro u _ v _ he
      exact congrArg Prod.fst he
    simp only [block, sum_image hi]
    refine (sum_le_sum (g := fun _ => 23*(E X)^2)
      (fun z _ => box_bound hx z.1 z.2)).trans ?_
    rw [sum_const, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (indices_card hx)).trans_eq (by ring)

/-- A dyadic width agrees with the real expression used in the text
once the singleton fallback has ceased to matter. -/
theorem dyadic_side {d : ℕ} (hd : 4 ≤ d) :
    side (2^d) = ⌊(2:ℝ)^d / (Real.logb 2 ((2:ℝ)^d))^2⌋₊ := by
  have ht : d^2 ≤ 2^d := by
    induction d, hd using Nat.le_induction with
    | base => norm_num
    | succ d h ih =>
      rw [pow_succ (2:ℕ) d]
      nlinarith [Nat.mul_le_mul_left d h]
  have hm : 1 ≤ 2^d / d^2 := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using ht)
  have he : (2:ℝ)^d = ((2^d:ℕ):ℝ) := by norm_cast
  have he' : (d:ℝ)^2 = ((d^2:ℕ):ℝ) := by norm_cast
  rw [side, E, Nat.clog_pow 2 d (by decide), max_eq_right hm, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one, he', he, Nat.floor_div_eq_div]

/-- Exact dyadic reading of the block budget, independent of the
asymptotic correctness threshold. -/
theorem dyadic_count {d : ℕ} (hd : 0 < d) :
    (block (2^d)).2 ≤ 460*d^6 := by
  have hx : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) hd.ne'
  simpa only [E, Nat.clog_pow 2 d (by decide)] using (block_spec hx).2

end Queries

end OddZeta.Search

#lint+ docBlameThm
