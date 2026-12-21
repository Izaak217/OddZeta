module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdExchange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Dependent third-kind values · v3.0.2

The logarithmic defect in the kernel formula is measured over the
initial field, even when that field has nonlinear logarithmic relations.
One geometric comparison over a larger field suffices.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Forms Forms.Abel Beta
open scoped Classical

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)] {s : D.Selection} [∀ i, LinearOrder (J i)] [Fintype I]
variable {B : IntermediateField ℚ ℂ} {U : Type} [Fintype U]
variable {E H : IntermediateField ℚ ℂ}

omit [Fintype I] [∀ i, Fintype (J i)] [∀ i, LinearOrder (J i)] in
/-- Ordinary adjunction preserves inclusions of the initial fields. -/
theorem ordinary_mono (D : Samples J) (h : E ≤ H) :
    ordinaryBase E D ≤ ordinaryBase H D := by
  change generated E D.ordinary ≤ IntermediateField.extendScalars (h.trans (early_le H D))
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨a,rfl⟩
  exact IntermediateField.subset_adjoin H (Set.range D.ordinary) ⟨a,rfl⟩

/-- Adjoining all ordinary values preserves the degree of an arbitrary
family in the larger field where the basis comparison holds. -/
theorem preserve (s : D.Selection) (hE : algebraicClosure ℚ ℂ ≤ E)
    (h : E ≤ H) (hi : AlgebraicIndependent H (D.restrict s.S).numbers)
    {V : Type} (r : V → ℂ) (hr : ∀ a, r a ∈ H) :
    Algebra.trdeg (ordinaryBase E D) (generated (ordinaryBase E D) r) =
      Algebra.trdeg E (generated E r) := by
  let L := generated E r
  have hl : L ≤ IntermediateField.extendScalars h := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨a,rfl⟩
    exact hr a
  let : Algebra L H := (IntermediateField.inclusion hl).toRingHom.toAlgebra
  have : IsScalarTower L H ℂ := .of_algebraMap_eq fun _ => rfl
  have hy : AlgebraicIndependent L (D.restrict s.S).ordinary :=
    ((D.restrict s.S).ordinary_independent hi).restrictScalars (algebraMap L H).injective
  rw [base_eq s hE]
  exact Kernel.exchange (E := E) (z := r) hy

/-- Arbitrary initial field inside the enlarged coefficient field. Only
the independent-point comparison over the latter is used. -/
theorem Differential.relative_kernel (g : Differential s) (hE : algebraicClosure ℚ ℂ ≤ E)
    (hT : 2*(Real.pi:ℂ)*Complex.I ∈ E) (h : E ≤ H) (hL : ∀ p, g.L p ∈ H)
    (hi : AlgebraicIndependent H (D.restrict s.S).numbers) (b : U → Square J) :
    Algebra.trdeg (ordinaryBase E D) (generated (ordinaryBase E D) (value D ∘ b)) =
      ↑(Module.finrank ℚ (Submodule.span ℚ (Set.range (symmetricRow s ∘ b)))) +
      Algebra.trdeg E (generated E (Kernel.remainder (symmetricRow s ∘ b) (g.total ∘ b))) := by
  let L := IntermediateField.extendScalars (ordinary_mono D h)
  have ht : AlgebraicIndependent L (triangle s) :=
    triangle_independent (s := s) (hE.trans h) (h hT) hi
  have hx (p) : g.L p ∈ L := early_le H D (hL p)
  rw [g.decomposition (ground D hE hT) hx ht b]
  congr 1
  apply preserve s hE h hi
  intro a
  have hu (p) : g.L p ∈ IntermediateField.extendScalars h := hL p
  exact Kernel.eval_mem (L := IntermediateField.extendScalars h) (x := g.total ∘ b)
    (fun u => g.total_in hu (b u)) a.val

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
