module

import Batteries.Tactic.Lint
public import OddZeta.PhaseBisectSignal
public import OddZeta.PhaseBisectResidues
public import OddZeta.PhaseBisectSolve
public import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseBisectPolynomial · v0.3.1

The exact ninth-degree inequality on the arithmetic parameter of one line.
-/

@[expose] public section

section
namespace OddZeta.Search.Phase.Bisect

open Finset

namespace Signal

/-- Cleared phase difference at n, written in Horner form. -/
def cleared (f : Signal) (q : ℕ) (a j : ℤ) (n : ℚ) : ℚ :=
  ((((f.α-a/(q:ℚ))*n + (f.β-j/(q:ℚ)))*n + f.γ)*n + f.d)*n + f.e

/-- Callback evaluated by the recursive sign solver. It needs no division by n. -/
def score (f : Signal) (q : ℕ) (a j : ℤ) (t : ℕ) : ℚ :=
  let n : ℚ := index q a j t
  n*(f.cleared q a j n)^2 - 1

/-- The integer label is the only relation needed to clear the denominators. -/
theorem cleared_eq (f : Signal) {q n : ℕ} {a j m : ℤ}
    (hq : 0 < q) (hn : 0 < n) (hj : (q:ℤ)*m-a*n = j) :
    f.cleared q a j n = (n:ℚ)^3*(f.value n - m) := by
  subst j
  unfold cleared value
  push_cast
  field_simp
  ring

/-- Exact match between the polynomial inequality and the phase test. -/
theorem score_iff (f : Signal) {q : ℕ} {a : ℤ}
    (hq : 0 < q) (hc : Nat.Coprime a.natAbs q) (j : ℤ) (t : ℕ)
    (hn : 0 < index q a j t) :
    f.score q a j t ≤ 0 ↔ f.passes (index q a j t) (point q a j t) := by
  have he (n x : ℚ) : n*(n^3*x)^2 = n^7*x^2 := by ring
  rw [score,passes,cleared_eq f hq hn (label_index hq hc j t),sub_nonpos,he]

open Polynomial

/-- Polynomial certificate for the computational callback. It is never evaluated
by the algorithm. Its variable is the progression parameter, not the order. -/
noncomputable def certificate (f : Signal) (q : ℕ) (a j : ℤ) : Polynomial ℚ :=
  let z := C (residue q a j:ℚ) + C (q:ℚ)*X
  z*((((C (f.α-a/(q:ℚ))*z+C (f.β-j/(q:ℚ)))*z+C f.γ)*z+C f.d)*z+C f.e)^2 - 1

/-- The upper bound remains valid when any coefficient vanishes. -/
theorem certificate_degree (f : Signal) (q : ℕ) (a j : ℤ) :
    (f.certificate q a j).natDegree ≤ 9 := by
  unfold certificate
  dsimp only
  compute_degree

/-- Evaluation of the certificate agrees with the Horner callback at all indices. -/
theorem certificate_eval (f : Signal) (q : ℕ) (a j : ℤ) (t : ℕ) :
    f.score q a j t = (f.certificate q a j).eval (t:ℚ) := by
  simp [score,cleared,index,certificate]

/-- No extra degree or sign hypothesis is needed at a specific line. -/
theorem score_degree (f : Signal) (q : ℕ) (a j : ℤ) : Degree 9 (f.score q a j) :=
  polynomial_degree (f.certificate q a j) (f.certificate_degree q a j)
    (f.certificate_eval q a j)

end Signal

end OddZeta.Search.Phase.Bisect
end

#lint+ docBlameThm
