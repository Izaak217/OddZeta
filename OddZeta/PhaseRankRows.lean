module

import Batteries.Tactic.Lint
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseRankRows · v0.3.1

Evaluation rows and the bordered conic determinant in Appendix A.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Finset Matrix

/-- Values of the six affine and quadratic monomials in the paper's order. -/
def evalRow (a b : ℤ) : Fin 6 → ℤ := ![1,a,b,a^2,a*b,b^2]

/-- An arbitrary first row followed by the five evaluation rows. -/
def sixRows (n m : Fin 5 → ℤ) (v : Fin 6 → ℤ) : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of (Fin.cases v (fun i => evalRow (n i) (m i)))

/-- The free first row can be read directly. -/
@[simp] theorem sixRows_zero (n m : Fin 5 → ℤ) (v : Fin 6 → ℤ) :
    sixRows n m v 0 = v := rfl

/-- Each successor row is a full monomial evaluation at the corresponding point. -/
@[simp] theorem sixRows_succ (n m : Fin 5 → ℤ) (v : Fin 6 → ℤ) (i : Fin 5) :
    sixRows n m v i.succ = evalRow (n i) (m i) := by
  funext l
  simp [sixRows]

end OddZeta.Search.Phase
end

#lint+ docBlameThm
