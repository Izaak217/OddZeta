module

import Batteries.Tactic.Lint
public import OddZeta.V3.GammaToricLower
public import OddZeta.V3.GammaWeightUpper
public import OddZeta.V3.GammaWeightOdd



/-! # Relative degree for every table of rational Gamma values · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GammaToric

open GammaWeight Period Beta
open scoped Classical

variable {N : ℕ} [NeZero N] {I : Type} [Fintype I] {B : IntermediateField ℚ ℂ}

/-- Lower rank bound for every sublist, without an assumption that its
columns are independent. Take a basis inside that particular sublist. -/
theorem degree_lower (hN : 2 ≤ N) (h : Available B N) (a : I → Num N) :
    (Module.finrank ℚ (Submodule.span ℚ (Set.range (weight ∘ a))) : Cardinal) ≤
      Algebra.trdeg B (generated B (gamma ∘ a)) := by
  obtain ⟨J,e,he,hs,hli⟩ := exists_linearIndependent' ℚ (weight ∘ a)
  let : Fintype J := Fintype.ofInjective e he
  let L := generated B (gamma ∘ a)
  let y : J → L := fun j => ⟨gamma (a (e j)),IntermediateField.subset_adjoin B
    (Set.range (gamma ∘ a)) ⟨e j,rfl⟩⟩
  have hy : AlgebraicIndependent B y :=
    AlgebraicIndependent.of_comp L.val (gamma_lower hN h (a ∘ e) hli)
  rw [← hs,finrank_span_eq_card hli,← Cardinal.mk_fintype]
  exact hy.cardinalMk_le_trdeg

/-- Both directions of the relative-degree formula. The analytic
upper bound uses only pi in the base. Only the reverse inequality
uses the geometric period input. -/
theorem degree (hN : 2 ≤ N) (hp : (Real.pi : ℂ) ∈ B) (h : Available B N)
    (a : I → Num N) :
    Algebra.trdeg B (generated B (gamma ∘ a)) =
      (Module.finrank ℚ (Submodule.span ℚ (Set.range (weight ∘ a))) : Cardinal) :=
  le_antisymm (trdeg_le B hp a) (degree_lower hN h a)

/-- The full table uses *all* numerators from one through N-1. -/
theorem degree_full (hN : 2 ≤ N) (hp : (Real.pi : ℂ) ∈ B) (h : Available B N) :
    Algebra.trdeg B (generated B (gamma (N := N))) = ((N.totient / 2 : ℕ) : Cardinal) := by
  simpa [rank_all] using degree hN hp h (id : Num N → Num N)

end OddZeta.V3.GammaToric

#lint+ docBlameThm
