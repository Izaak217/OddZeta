module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdLogs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Dependent third-kind values · v3.0.2

Algebraic coefficient version. A single old space of evaluated
logarithmic classes is used across all curves. No comparison is needed to
compute the coefficients or establish the reductions.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Forms Forms.Abel Beta
open scoped Classical

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)] {s : D.Selection}
variable {g : Differential s} {H : Submodule AlgNumbers ℂ}
    {B E : IntermediateField ℚ ℂ}

/-- Algebraic coordinates of each original logarithm in the complement. -/
def Complement.coeff (c : Complement g H) (p : Square J) : c.W → AlgNumbers :=
  (c.reduce p).choose

/-- Each original logarithm has the indicated coordinates in the quotient. -/
theorem Complement.coeff_eq (c : Complement g H) (p : Square J) :
    H.mkQ (g.L p) = ∑ a, c.coeff p a • H.mkQ (c.w a) := by
  have he : H.mkQ (g.L p - ∑ a, c.coeff p a • c.w a) = 0 :=
    (Submodule.Quotient.mk_eq_zero H).mpr (c.reduce p).choose_spec
  simpa only [map_sub,map_sum,map_smul,sub_eq_zero] using he

/-- The coefficient sum for the second logarithm after symmetry. -/
def Complement.logRow (c : Complement g H) (p : Square J) (a : c.W) : AlgNumbers :=
  c.coeff p a + ∑ b : Fiber s p.1,
    (coord s p.1 p.2.2 b:AlgNumbers) * c.coeff ⟨p.1,b,p.2.1⟩ a

/-- The combined row equals the corrected logarithmic class, including
the reflected contribution. -/
theorem Complement.logRow_eq (c : Complement g H) (p : Square J) :
    H.mkQ (g.total p) = ∑ a, c.logRow p a • H.mkQ (c.w a) := by
  obtain ⟨i,j,k⟩ := p
  have he (q : ℚ) (x : ℂ) : (q:ℂ) * x = (q:AlgNumbers) • x := by
    rw [Algebra.smul_def,map_ratCast]
  simp only [Differential.total,he,map_add,map_sum,map_smul,c.coeff_eq,logRow,
    add_smul,Finset.sum_add_distrib,Finset.sum_smul,Finset.smul_sum,mul_smul]
  rw [Finset.sum_comm (s := Finset.univ (α := c.W)) (t := Finset.univ (α := Fiber s i))]

/-- The residual after logarithmic elimination is in the old subspace. -/
theorem Complement.total_mem (c : Complement g H) (p : Square J) :
    g.total p - (∑ a, c.logRow p a • c.w a) ∈ H := by
  apply (Submodule.Quotient.mk_eq_zero H).mp
  change H.mkQ (g.total p - _) = 0
  rw [map_sub,map_sum,c.logRow_eq]
  simp only [map_smul,sub_self]

variable [∀ i, LinearOrder (J i)]

/-- Algebraic matrix of the symmetric pairs and the common logarithmic
quotient. There is no factor one half in the symmetric coordinates. -/
def Complement.matrix (c : Complement g H) (p : Square J) :
    Pair (Fiber s) ⊕ c.W → AlgNumbers :=
  Sum.elim (fun u => (symmetricRow s p u:AlgNumbers)) (c.logRow p)

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
