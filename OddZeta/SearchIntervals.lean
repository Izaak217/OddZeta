module

import Batteries.Tactic.Lint
public import OddZeta.SearchDyadic
public import OddZeta.SearchRealList
public import OddZeta.SearchRange
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp


/-! # OddZeta.SearchIntervals · v0.3.1

Exact real-block conversion using integer endpoints, with query and index bounds.
-/

@[expose] public section

namespace OddZeta.Search

open Finset

open Filter

namespace Queries

/-- The only two endpoint inputs of a general dyadic interval search. -/
def interval (l r : ℕ) : Finset (ℕ × ℕ) × ℕ :=
  let t := clipped l
  (t.1.filter (fun z => z.1 < r),t.2)

/-- The computed integer interval realizes the real dyadic endpoints.
No real test remains inside the search. -/
theorem interval_eq :
    ∀ᶠ X : ℝ in atTop, (interval ⌈X⌉₊ ⌈2*X⌉₊).1 = realList X := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp clipped_eq
  filter_upwards [eventually_ge_atTop (T:ℝ)] with X hx
  have h := hT ⌈X⌉₊ (Nat.cast_le.mp (hx.trans (Nat.le_ceil _)))
  ext z
  simp only [interval, realList, mem_filter, h, Nat.lt_ceil]

/-- The integer binary budget at the lower integer endpoint equals
the real binary ceiling logarithm exactly. -/
theorem real_depth {X : ℝ} (hx : 0 < X) :
    E ⌈X⌉₊ = ⌈Real.logb 2 X⌉₊ := by
  apply eq_of_forall_ge_iff
  intro k
  rw [E, Nat.clog_le_iff_le_pow (by decide), Nat.ceil_le, Nat.ceil_le,
    Real.logb_le_iff_le_rpow (by norm_num) hx, Real.rpow_natCast]
  norm_cast

/-- A direct continuous estimate for the number of exact queries. -/
theorem interval_budget {X : ℝ} (hx : 1 < X) :
    ((interval ⌈X⌉₊ ⌈2*X⌉₊).2:ℝ) ≤ 460*(Real.logb 2 X+1)^6 := by
  have ht : 1 < ⌈X⌉₊ := Nat.lt_ceil.mpr (by simpa using hx)
  have he := clipped_budget ht
  rw [real_depth (zero_lt_one.trans hx)] at he
  have h := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : (1:ℝ) < 2) hx.le)
  simp only [interval]
  refine (Nat.cast_le.mpr he).trans ?_
  push_cast
  gcongr

/-- Every required row index in a clipped dyadic box stays on a linear
scale. Trying either parity can overshoot the order by just one. -/
theorem near_bound {X : ℕ} (hx : 1 < X) {z : ℕ × ℕ} {n N : ℕ}
    (h : near (cut X z) n N) :
    0 < n ∧ n ≤ 2*X ∧ X ≤ N ∧ N < 6*X := by
  simp only [near,cut,tile,offset] at h
  omega

/-- In particular all final validation calls, including rejected parity
outputs on arbitrary inputs, have bounded order and start. -/
theorem validation_bound {X : ℕ} (hx : 1 < X) {z : ℕ × ℕ} (hz : z ∈ retained X)
    {s : ℕ} (hs : s < 2) (x y : ℚ) :
    let v := (cut X z).trial x y s
    0 < v.1 ∧ v.1 ≤ 2*X ∧ X ≤ v.2 ∧ v.2 < 6*X := by
  have h := trialWith_eq (cut_valid hz) hs (a := diffA x) (c := diffC y)
    (g := fun n j => slope n (j+1)) (x := x) (y := y)
    (fun _ _ _ => ⟨rfl,rfl,rfl⟩)
  exact near_bound hx h.2

end Queries

end OddZeta.Search

#lint+ docBlameThm
