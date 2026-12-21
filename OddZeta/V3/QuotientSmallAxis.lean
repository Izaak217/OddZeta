module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientAxes
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientSmallAxis · v3.0.0

At orders two and three the even block already fills the full degree.
The odd block at order three is missing just the constant slot.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Arch

open Polynomial Finset

variable {P : ℝ[X]} {m ε s : ℕ} {u a b : ℝ}

/-- As many nodes as the full degree bound force the zero polynomial,
including at either endpoint of the spacing interval. -/
theorem Hits.full (h : Hits P m ε u) (hu : 0 ≤ u) (hd : P.natDegree < m) :
    P = 0 := by
  rcases hu.eq_or_lt with hz|hp
  · have ht : (taylor 1 P).natDegree < m := by rw [natDegree_taylor]; exact hd
    apply (taylor_eq_zero 1 P).mp
    ext k
    rw [coeff_zero]
    rcases lt_or_ge k m with hk|hk
    · exact h.1 hz.symm k hk
    exact coeff_eq_zero_of_natDegree_lt (ht.trans_le hk)
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
    (f := fun j : Fin m => pos u (2*j.val+ε)) _ (fun i => h.2 hp _ i.isLt)
  · rwa [Fintype.card_fin]
  intro i j he
  simp only [pos, add_right_inj, mul_right_inj' hp.ne', sub_left_inj,
    Nat.cast_inj] at he
  exact Fin.ext (by omega)

/-- A quadratic with zero constant term and two positive roots counted
with multiplicity is zero. -/
theorem odd_quadratic (h : Hits P 2 1 u) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hd : P.natDegree < 3) (hz : P.coeff 0 = 0) : P = 0 := by
  by_contra hp
  have hr := h.count (e := 0) hp hu hu' (fun _ hh => by omega)
  obtain ⟨Q,hQ,hq,hv,_⟩ := cut_one (n := 2) (by decide) (P := P) (by omega)
  obtain ⟨R,hR,hr',_,he⟩ := cut_one (n := 1) (by decide) (P := Q) (by omega)
  have he' : R = 0 := by
    apply leadingCoeff_eq_zero.mp
    rw [leadingCoeff, show R.natDegree = 0 by omega, hr' _ (by decide), hq _ (by decide), hz]
  have := he he'
  omega

/-- Uniform statement for every order at least two. -/
theorem axis_zero_all {v : Vector s ℝ} (hs : 1 < s) (hv : Free v)
    (ha : a ≠ 0) (hb : b ≠ 0) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hp : Hits (poly a b v) (evens s) 0 u)
    (hq : Hits (poly (-b) a v) (odds s) 1 u) : v = 0 := by
  by_cases hs' : 4 ≤ s
  · exact axis_zero hs' hv ha hb hu hu' hp hq
  have he := hp.full hu ((degree_poly (by omega) a b v).trans_le (by unfold evens; omega))
  apply projections_zero ha he
  have hd := degree_poly (by omega) (-b) a v
  rcases show s = 2 ∨ s = 3 by omega with rfl|rfl
  · exact hq.full hu hd
  have hz := (hv.matching ha hb 0 (by decide)).mp
    (by rw [he, coeff_zero] : (poly a b v).coeff 0 = 0)
  exact odd_quadratic hq hu hu' hd hz


end OddZeta.V3.Quotient.Window.Arch

#lint+ docBlameThm
