module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreLogBridgeTranslations
public import OddZeta.V3.LegendreDependentThirdClasses
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Legendre logarithmic quotient · v3.0.3

Each pole logarithm is the evaluation of its formal multiplicative
class modulo the Tate line. After reflection, both logarithmic contributions
are evaluated in the same quotient.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.LogBridge

open Lerch Lerch.Primitive
open scoped Classical TensorProduct

open Third Third.Dependent

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)] {s : D.Selection}
variable {g : Differential s}

/-- The formal multiplicative pole class [u] divided by twice the
positive clearing integer. -/
def poleClass (g : Differential s) (p : Square J) : V :=
  (2 * (g.N p.1 p.2.2:AlgNumbers))⁻¹ • bracket (g.ratio p)

/-- The reflected logarithmic row, before quotienting. -/
def totalClass (g : Differential s) (p : Square J) : V :=
  poleClass g p + ∑ b : Third.Dependent.Fiber s p.1,
    (coord s p.1 p.2.2 b:AlgNumbers) • poleClass g ⟨p.1,b,p.2.1⟩

/-- The real or complex branch changes the evaluation only by a
multiple of the Tate period. -/
theorem pole_difference (g : Differential s) (p : Square J) :
    g.L p - reading (poleClass g p) ∈ Submodule.span AlgNumbers {tau} := by
  have he : ((2 * (g.N p.1 p.2.2:AlgNumbers))⁻¹ * (Abelian.turns (g.ratio p):AlgNumbers)) •
      tau ∈ Submodule.span AlgNumbers {tau} :=
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  obtain ⟨ha,hn⟩ := g.ratio_data p
  convert he using 1
  rw [Differential.L,poleClass,map_smul,read_bracket ha hn]
  simp only [Algebra.smul_def,map_inv₀,map_mul,map_ofNat,map_natCast,map_ratCast,div_eq_mul_inv]
  ring

/-- Evaluation of a formal pole class in the actual logarithmic quotient. -/
theorem pole_realize (g : Differential s) (p : Square J) :
    realize (prior.mkQ (poleClass g p)) = known.mkQ (g.L p) := by
  have h : known.mkQ (g.L p - reading (poleClass g p)) = 0 :=
    (Submodule.Quotient.mk_eq_zero known).mpr
      ((show Submodule.span AlgNumbers {tau} ≤ known from le_sup_right) (pole_difference g p))
  rw [map_sub,sub_eq_zero] at h
  exact h.symm

/-- Compatibility of the full two-step elimination with the quotient. -/
theorem total_realize (g : Differential s) (p : Square J) :
    realize (prior.mkQ (totalClass g p)) = known.mkQ (g.total p) := by
  have he (q : ℚ) (x : ℂ) : (q:ℂ) * x = (q:AlgNumbers) • x := by
    rw [Algebra.smul_def,map_ratCast]
  simp only [totalClass,Differential.total,he,map_add,map_sum,map_smul,pole_realize]

/-- A selected complement of evaluated logarithms gives independent
formal quotient classes already before the lower-bound comparison. -/
theorem formal_independent (c : Complement g known) :
    LinearIndependent AlgNumbers (prior.mkQ ∘ poleClass g ∘ c.pick) := by
  apply LinearIndependent.of_comp realize
  have he : realize ∘ prior.mkQ ∘ poleClass g ∘ c.pick = known.mkQ ∘ g.L ∘ c.pick := by
    funext a
    exact pole_realize g (c.pick a)
  rw [he]
  exact c.independent

end OddZeta.V3.Legendre.LogBridge
end

#lint+ docBlameThm
