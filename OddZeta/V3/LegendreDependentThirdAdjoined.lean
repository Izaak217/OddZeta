module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreDependentThirdTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Dependent third-kind values · v3.0.2

When the ground field already contains all the logarithmic entries
only the symmetric coordinates remain. The enlarged family may contain
any other logarithms covered by the independent-point comparison.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.Third.Dependent

open Forms Forms.Abel Beta
open scoped Classical

variable {I : Type} {J : I → Type} {D : Samples J} [∀ i, Fintype (J i)] {s : D.Selection} [∀ i, LinearOrder (J i)] [Fintype I]
variable {B : IntermediateField ℚ ℂ} {U : Type} [Fintype U]
variable {E : IntermediateField ℚ ℂ} {W : Type} {w : W → ℂ}

/-- The symmetric projection alone computes the degree over any extension
containing the logarithms and preserving independence of the triangle. -/
theorem Differential.adjoined (g : Differential s) (h : Ground D B)
    {L : IntermediateField B ℂ} (hL : ∀ p, g.L p ∈ L)
    (hi : AlgebraicIndependent L (triangle s)) (b : U → Square J) :
    Algebra.trdeg L (generated L (value D ∘ b)) =
      ↑(Module.finrank ℚ (Submodule.span ℚ (Set.range (symmetricRow s ∘ b)))) := by
  have hb : B ≤ L.restrictScalars ℚ := fun _ hx => L.algebraMap_mem (⟨_,hx⟩ : B)
  have hh : Ground D (L.restrictScalars ℚ) :=
    ⟨h.alg.trans hb,hb h.tate,fun a => hb (h.ordinary a)⟩
  have he (u : U) : T D (b u) - (∑ v, (symmetricRow s (b u) v:ℂ) * triangle s v) ∈ L := by
    rw [symmetric_eval]
    have hx : T D (b u) - quad s (b u) - g.total (b u) ∈ L := hb (g.twice h (b u))
    simpa only [sub_add_cancel] using L.add_mem hx (g.total_in hL (b u))
  let k : U → L := fun u => ⟨_,he u⟩
  have ht : T D ∘ b = AbelianRank.read k (symmetricRow s ∘ b) (triangle s) := by
    have hc (x : ℚ) : algebraMap L ℂ (algebraMap ℚ L x) = (x:ℂ) := by
      change algebraMap L ℂ (x : L) = _
      rw [map_ratCast]
    funext u
    simp only [Function.comp_apply,AbelianRank.read,AbelianRank.pair,Algebra.smul_def,hc]
    exact (sub_add_cancel _ _).symm
  have hf : generated L (value D ∘ b) = generated L (T D ∘ b) := hh.field b
  rw [hf,ht]
  exact AbelianRank.degree hi k _

/-- Symmetric rank after adjoining any family containing all the required
logarithms. This requires no separate Kummer comparison. -/
theorem Differential.geometric_adjoined (g : Differential s) (t : Tests s E w)
    (hE : algebraicClosure ℚ ℂ ≤ E) (hT : 2*(Real.pi:ℂ)*Complex.I ∈ E)
    (hL : ∀ p, g.L p ∈ generated (ordinaryBase E D) w) (b : U → Square J) :
    Algebra.trdeg (generated (ordinaryBase E D) w)
      (generated (generated (ordinaryBase E D) w) (value D ∘ b)) =
      ↑(Module.finrank ℚ (Submodule.span ℚ (Set.range (symmetricRow s ∘ b)))) :=
  g.adjoined (ground D hE hT) hL (t.triangle hE hT) b

end OddZeta.V3.Legendre.Third.Dependent
end

#lint+ docBlameThm
