module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientRoots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientAxes · v3.0.0

The two parity blocks correspond to rotated real coordinate axes.
At all but the two highest powers exactly one coefficient is free.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Window.Arch

open Polynomial Finset

variable {s : ℕ} {a b u : ℝ}

/-- A column vector indexed by residue and power k−1. -/
abbrev Vector (s : ℕ) (F : Type*) := Fin 2 × Fin s → F

/-- Lower critical directions are excluded from the square being tested. -/
def Free {F : Type*} [Zero F] (v : Vector s F) : Prop :=
  ∀ t p, p.val < s-2 → p.val % 2 = t.val → v (t,p) = 0

/-- Coefficient of the projected polynomial on a real axis. -/
def part (a b : ℝ) (v : Vector s ℝ) (p : Fin s) : ℝ :=
  a * v (0,p) + b * v (1,p)

/-- Projection onto the axis (a,b), as a polynomial in the normalized position. -/
def poly (a b : ℝ) (v : Vector s ℝ) : ℝ[X] :=
  ∑ p : Fin s, monomial p.val (part a b v p)

variable {v : Vector s ℝ}

/-- Coefficients of the projected polynomial. -/
theorem coeff_poly (a b : ℝ) (v : Vector s ℝ) (p : Fin s) :
    (poly a b v).coeff p.val = part a b v p := by
  rw [poly, finsetSum_coeff, sum_eq_single_of_mem p (mem_univ _)]
  · rw [coeff_monomial, Finsupp.single_eq_same]
  intro q _ hq
  rw [coeff_monomial, Finsupp.single_eq_of_ne (Fin.val_ne_of_ne hq.symm)]

/-- The degree stays below the length of the circle jet. -/
theorem degree_poly (hs : 0 < s) (a b : ℝ) (v : Vector s ℝ) :
    (poly a b v).natDegree < s := by
  by_cases hp : poly a b v = 0
  · rw [hp, natDegree_zero]; exact hs
  by_contra! hn
  apply leadingCoeff_ne_zero.mpr hp
  generalize hm : (poly a b v).natDegree = m at hn
  rw [leadingCoeff, hm, poly, finsetSum_coeff]
  exact sum_eq_zero fun i _ => by
    rw [coeff_monomial, Finsupp.single_eq_of_ne (by omega)]

/-- Evaluation in power coordinates. -/
theorem eval_poly (a b : ℝ) (v : Vector s ℝ) (x : ℝ) :
    (poly a b v).eval x = ∑ p : Fin s, part a b v p * x ^ p.val := by
  simp [poly, eval_finsetSum, eval_monomial]

/-- A rotation interchanges the two nonzero scales of each lower column. -/
theorem Free.matching (hv : Free v) (ha : a ≠ 0) (hb : b ≠ 0)
    (k : ℕ) (hk : k < s-2) :
    (poly a b v).coeff k = 0 ↔ (poly (-b) a v).coeff k = 0 := by
  let p : Fin s := ⟨k, by omega⟩
  change (poly a b v).coeff p.val = 0 ↔ (poly (-b) a v).coeff p.val = 0
  rw [coeff_poly, coeff_poly, part, part]
  rcases Nat.mod_two_eq_zero_or_one p.val with ht|ht
  · simp [hv 0 p hk ht, ha, hb]
  simp [hv 1 p hk ht, ha, hb]

/-- Products of matching coefficients alternate in sign below the free pair. -/
theorem Free.flipping (hv : Free v) (a b : ℝ) (k : ℕ) (hk : k+1 < s-2) :
    (poly a b v).coeff k * (poly a b v).coeff (k+1) *
      ((poly (-b) a v).coeff k * (poly (-b) a v).coeff (k+1)) ≤ 0 := by
  let p : Fin s := ⟨k, by omega⟩
  let q : Fin s := ⟨k+1, by omega⟩
  have hp : p.val = k := rfl
  have hq : q.val = p.val + 1 := rfl
  rw [show k+1 = q.val by rfl, show k = p.val by rfl, coeff_poly, coeff_poly,
    coeff_poly, coeff_poly]
  unfold part
  rcases Nat.mod_two_eq_zero_or_one p.val with ht|ht
  · rw [hv 0 p (by omega) ht, hv 1 q hk (by rw [Fin.val_one]; omega)]
    nlinarith only [sq_nonneg (a*b*v (1,p)*v (0,q))]
  rw [hv 1 p (by omega) ht, hv 0 q hk (by rw [Fin.val_zero]; omega)]
  nlinarith only [sq_nonneg (a*b*v (0,p)*v (1,q))]

/-- Two orthogonal zero projections give zero in each coordinate. -/
theorem projections_zero (ha : a ≠ 0) (hp : poly a b v = 0) (hq : poly (-b) a v = 0) :
    v = 0 := by
  have hd : a^2 + b^2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)).ne'
  funext ⟨t,p⟩
  have he := (coeff_poly a b v p).symm
  have ho := (coeff_poly (-b) a v p).symm
  rw [hp, coeff_zero, part] at he
  rw [hq, coeff_zero, part] at ho
  apply mul_left_cancel₀ hd
  rw [Pi.zero_apply, mul_zero]
  fin_cases t
  · change (a^2 + b^2) * v (0,p) = 0
    linear_combination a * he - b * ho
  change (a^2 + b^2) * v (1,p) = 0
  linear_combination b * he + a * ho

/-- No free vector survives the two parity blocks at any normalized spacing
between zero and one. This includes both endpoints. -/
theorem axis_zero (hs : 4 ≤ s) (hv : Free v) (ha : a ≠ 0) (hb : b ≠ 0)
    (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hp : Hits (poly a b v) (evens s) 0 u)
    (hq : Hits (poly (-b) a v) (odds s) 1 u) : v = 0 := by
  let e := if u = 1 then 1 else 0
  have h₁ : e ≤ 1 := by unfold e; split <;> decide
  have h₂ : e = 1 → (poly a b v).coeff 0 = 0 := by
    intro he
    have he' : u = 1 := by by_contra hh; simp [e,hh] at he
    subst u
    exact hp.zero (by unfold evens; omega)
  have h₃ : u = 1 → 0 = (0 : ℕ) → 0 < e := by
    intro he _
    simp [e,he]
  obtain ⟨hz, hz'⟩ := paired_zero hs (degree_poly (by omega) a b v)
    (degree_poly (by omega) (-b) a v) (hv.matching ha hb) (hv.flipping a b) h₁ h₂
    (fun hr => hp.count hr hu hu' h₃)
    (fun hr => hq.count (e := 0) hr hu hu' (fun _ h => by omega))
  exact projections_zero ha hz hz'


end OddZeta.V3.Quotient.Window.Arch

#lint+ docBlameThm
