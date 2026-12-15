module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowRedTransport
public import OddZeta.SingleRowDiagStep
public import OddZeta.SingleRowSpacing
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
/-! # OddZeta.SingleRowDiagPoly · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

open Polynomial Kernel.Den

/-- Negative grid-ratio numerator at the translated polynomial variable. -/
noncomputable def diagN (p i : ℕ) : (ZMod p)[X] :=
  let x := X + C (i:ZMod p)
  (-x^4)*(x+1)

/-- Common denominator of both cleared diagonal terms. -/
noncomputable def diagD (p i : ℕ) : (ZMod p)[X] :=
  let x := X + C (i:ZMod p)
  32*(2*x+1)^5

/-- The two cleared diagonal terms, including the common factor four. -/
noncomputable def diagL (p e i : ℕ) : (ZMod p)[X] :=
  let x := X + C (i:ZMod p)
  let y := x+C (e:ZMod p)
  (if e=0 then 16*(2*x+1)^4 else 16*x^4)*(4*x+2)*(x+2*y)*4 +
    (if e=0 then 16*x^4 else x^4)*(2*y^2+6*(x+1)*y+5*(x+1)^2)*4

/-- Polynomial obtained after clearing h diagonal steps, up to the
nonzero normalization and the powers of 32. -/
noncomputable def diagPoly (p e h : ℕ) : (ZMod p)[X] :=
  transport (diagN p) (diagD p) (diagL p e) h

/-- Degree at most 5(h+1)+1. -/
theorem diag_degree (p e h : ℕ) : (diagPoly p e (h+1)).natDegree ≤ 5*h+6 := by
  refine transport_degree ?_ ?_ ?_ h
  · intro i
    dsimp only [diagN]
    compute_degree
  · intro i
    dsimp only [diagD]
    compute_degree
  · intro i
    dsimp only [diagL]
    split <;> compute_degree

/-- Evaluation of the signed numerator at a natural left endpoint. -/
theorem diagN_eval (p b i : ℕ) :
    eval (b:ZMod p) (diagN p i) = ((-(diagNum (b+i):ℤ):ℤ):ZMod p) := by
  simp [diagN,diagNum,neg_mul]

/-- Evaluation of the common denominator at a natural left endpoint. -/
theorem diagD_eval (p b i : ℕ) :
    eval (b:ZMod p) (diagD p i) = ((diagDen (b+i):ℤ):ZMod p) := by
  simp [diagD,diagDen]

/-- The two offsets 0 and 1 are both represented by the diagonal polynomial. -/
theorem diagL_eval {e : ℕ} (he : e ≤ 1) (p b i : ℕ) :
    eval (b:ZMod p) (diagL p e i) =
      ((diagTerm e (b+i) 0 + diagTerm e (b+i) 1:ℕ):ZMod p) := by
  interval_cases e <;>
    simp [diagL,diagTerm,diagWeight,coefficient] <;> ring

/-- A pair of diagonal zeros off the boundary gives a root, using only
the first Taylor order and integral multipliers throughout. -/
theorem diag_root {p b e h : ℕ} [Fact p.Prime] (hp : 13<p) (he : e ≤ 1)
    (hc : p < 2*b) (hu : b+h+e < p)
    (hl : (carrySum p b (b+e):ZMod p)=0)
    (hr : (carrySum p (b+h) (b+h+e):ZMod p)=0) :
    (diagPoly p e h).IsRoot (b:ZMod p) := by
  apply red_root (Y:=fun i => diagY p e (b+i)) (A:=fun i => -(diagNum (b+i):ℤ))
    (B:=fun i => diagDen (b+i))
  · simpa only [Nat.add_zero] using diag_zero hp hc (by omega) hl
  · exact diag_zero hp (by omega) hu hr
  · exact diagN_eval p b
  · exact diagD_eval p b
  · intro i hi
    rw [diagL_eval he,Int.cast_neg,Int.cast_natCast,Int.cast_natCast,← Nat.add_assoc]
    exact red_of_agree (diag_step hp (by omega) (by omega) he) (Red.nat _)

end OddZeta.SingleRow

#lint+ docBlameThm

