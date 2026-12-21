module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodBounds
public import OddZeta.V3.EllipticJoint



/-! # Regularity of the finite orbit tests · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Period


open Elliptic Finset
variable {F K I A T : Type} [Field F] [Field K] [Algebra F K] [Fintype I] [Fintype A]

/-- Vary every compact matrix while fixing the affine entries. -/
theorem table_regular (a : Mark I A) (x : A → K) :
    Regular (fun M => table M x a) :=
  (Regular.prod univ (fun i M => entry (M i) (a.1 i))
    (fun i _ => component_regular i _ _ _)).mul (.const _)

/-- Vary the affine entries on an arbitrary polynomially parametrized family. -/
theorem table_line {E : Type} [AddCommGroup E] [Module K E]
    (a : Mark I A) (M : I → Mat K) (x : E → A → K)
    (hx : ∀ i, LineTest K (fun t => x t i)) :
    LineTest K (fun t => table M (x t) a) :=
  (LineTest.const _).mul (LineTest.prod univ (fun i t => x t i ^ a.2 i)
    (fun i _ => (hx i).pow _))

end OddZeta.V3.Period

#lint+ docBlameThm
