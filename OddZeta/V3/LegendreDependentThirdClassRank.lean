module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdClasses
public import OddZeta.V3.LegendreDependentThirdJoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Dependent third-kind values · v3.0.2

Exact algebraic row rank over the ordinary field. The extra independence
condition concerns only the selected finite logarithms over the early field.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Forms Forms.Abel Beta
open scoped Classical

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)] {s : D.Selection}
variable {g : Differential s} {H : Submodule AlgNumbers ℂ}
    {B E : IntermediateField ℚ ℂ}
variable [∀ i, LinearOrder (J i)] [Fintype I] {U : Type}

/-- Affine form of the actual normalized observations over the old field. -/
theorem Complement.read_eq [Algebra AlgNumbers B] [IsScalarTower AlgNumbers B ℂ]
    (c : Complement g H) (h : Ground D B) (hH : ∀ x ∈ H, x ∈ B) (b : U → Square J) :
    ∃ k : U → B, T D ∘ b = AbelianRank.read k (c.matrix ∘ b) (generators s c.w) := by
  have he (p) : AbelianRank.pair B (generators s c.w) (c.matrix p) =
      quad s p + ∑ a, c.logRow p a • c.w a := by
    rw [AbelianRank.pair,Fintype.sum_sum_type,← symmetric_eval s p]
    simp only [matrix,generators,Sum.elim_inl,Sum.elim_inr,Algebra.smul_def,
      ← IsScalarTower.algebraMap_apply,map_ratCast]
  have hm (p) : T D p - AbelianRank.pair B (generators s c.w) (c.matrix p) ∈ B := by
    convert B.add_mem (g.twice h p) (hH _ (c.total_mem p)) using 1
    rw [he]
    ring
  refine ⟨fun u => ⟨_,hm (b u)⟩,?_⟩
  funext u
  exact (sub_add_cancel _ _).symm

variable [Fintype U]

/-- Algebraic version of the row-rank equality for arbitrary ordered
selections. The independent coordinates are actual logarithms and the
normalized basis triangle. -/
theorem Complement.degree (c : Complement g H) (h : Ground D B)
    (hH : ∀ x ∈ H, x ∈ B) (hi : AlgebraicIndependent B (generators s c.w))
    (b : U → Square J) :
    Algebra.trdeg B (generated B (value D ∘ b)) =
      ↑(Module.finrank AlgNumbers (Submodule.span AlgNumbers (Set.range (c.matrix ∘ b)))) := by
  let : Algebra AlgNumbers B := (IntermediateField.inclusion h.alg).toRingHom.toAlgebra
  have : IsScalarTower AlgNumbers B ℂ := .of_algebraMap_eq fun _ => rfl
  obtain ⟨k,hk⟩ := c.read_eq h hH b
  rw [h.field b,hk]
  exact AbelianRank.degree hi k _

/-- Exact rank in the presence of an old logarithmic space common to
all the curves. The elliptic test is required only at the rational basis. -/
theorem Complement.geometric (c : Complement g H) (t : Tests s E c.w)
    (hE : algebraicClosure ℚ ℂ ≤ E) (hT : 2*(Real.pi:ℂ)*Complex.I ∈ E)
    (hH : ∀ x ∈ H, x ∈ E) (hw : AlgebraicIndependent E c.w) (b : U → Square J) :
    Algebra.trdeg (ordinaryBase E D) (generated (ordinaryBase E D) (value D ∘ b)) =
      ↑(Module.finrank AlgNumbers (Submodule.span AlgNumbers (Set.range (c.matrix ∘ b)))) :=
  c.degree (ground D hE hT) (fun x hx => early_le E D (hH x hx)) (t.joint hE hT hw) b

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
