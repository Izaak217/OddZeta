module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchRank
public import OddZeta.V3.RelativeMotion

/-! # Separating Kummer translations from the higher bracket test · v3.0.0

All weight-one entries are handled first, including nonendpoints. The higher-weight
coefficient field is enlarged by exactly these selected weight-one values.
-/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open MvPolynomial Symbols

variable {I U G K : Type} [AddCommGroup U] [Module ℂ U]
  [Group G] [Field K] {R : RowTheory G K}

/-- A Kummer direction on the quotient by the fixed benchmark classes. -/
def firstMotion (X : I → U) (z : I → ℂ) (L : U →ₗ[ℂ] ℂ) (i : I) : ℂ :=
  z i + L (X i)

/-- Independent weight-one symbols on that quotient give all translations. -/
theorem firstMotion_surjective {X : I → U} (hX : LinearIndependent ℂ X) (z : I → ℂ) :
    Function.Surjective (firstMotion X z) := by
  intro y
  obtain ⟨L, hL⟩ := (Finsupp.linearCombination ℂ X).exists_leftInverse_of_injective
    (linearIndependent_iff_ker.mp hX)
  refine ⟨(Finsupp.linearCombination ℂ (y - z)).comp L, ?_⟩
  funext i
  have hi : L (X i) = Finsupp.single i 1 := by
    have he := DFunLike.congr_fun hL (Finsupp.single i 1)
    simpa only [LinearMap.comp_apply, LinearMap.id_apply,
      Finsupp.linearCombination_single, one_smul] using he
  simp only [firstMotion, LinearMap.comp_apply, hi, Finsupp.linearCombination_single,
    one_smul, Pi.sub_apply, add_sub_cancel]

/-- The weight-one test uses ordinary translations, with no bracket of length one. -/
theorem first_independent (test : R.FixedLine) {z : I → ℂ} {X : I → U}
    (present : RowExpansion R comparisonField z (firstMotion X z))
    (rank : LinearIndependent ℂ X) :
    AlgebraicIndependent comparisonField z := by
  apply algebraicIndependent_iff.mpr
  intro p hp
  apply MvPolynomial.map_injective (algebraMap comparisonField ℂ)
    (algebraMap comparisonField ℂ).injective
  apply MvPolynomial.funext
  intro x
  rw [MvPolynomial.eval_map, map_zero, map_zero]
  obtain ⟨L, rfl⟩ := firstMotion_surjective rank z x
  exact propagate test present p hp L

/-- The exact positions requiring a first Kummer comparison. -/
abbrev First (w : I → ℕ) := {i : I // ¬2 ≤ w i}

/-- Every bracket certificate below has order at least two. -/
abbrev Higher (w : I → ℕ) := {i : I // 2 ≤ w i}

/-- The selected first-order coordinates. -/
def firstValues (w : I → ℕ) (z : I → ℂ) (i : First w) := z i.val

/-- The selected higher coordinates. -/
def higherValues (w : I → ℕ) (z : I → ℂ) (i : Higher w) := z i.val

/-- The higher comparison takes place over the original benchmark and the newly
proved weight-one coordinates. -/
def firstField (w : I → ℕ) (z : I → ℂ) : IntermediateField comparisonField ℂ :=
  IntermediateField.adjoin comparisonField (Set.range (firstValues w z))

/-- The relative independence criterion for this disjoint partition. -/
theorem independent_split (w : I → ℕ) (z : I → ℂ) :
    AlgebraicIndependent comparisonField z ↔
      AlgebraicIndependent comparisonField (firstValues w z) ∧
      AlgebraicIndependent (firstField w z) (higherValues w z) := by
  let e : Higher w ⊕ First w ≃ I := Equiv.sumCompl (fun i => 2 ≤ w i)
  have he : z ∘ e = Sum.elim (higherValues w z) (firstValues w z) := by
    funext i
    cases i <;> rfl
  rw [← algebraicIndependent_equiv e, he, AlgebraicIndependent.sumElim_iff]
  exact and_congr_right fun _ => IntermediateField.algebraicIndependent_adjoin_iff.symm

variable {G' K' : Type} [Group G'] [Field K'] {R' : RowTheory G' K'}

/-- Two independent fixed-line tests. Bracket certificates are required only on
the higher coordinates, after extending the first-order coefficient field. -/
theorem independent_from_tests [Fintype I] (w : I → ℕ) (z : I → ℂ)
    (test₁ : R.FixedLine) {X : First w → U}
    (present₁ : RowExpansion R comparisonField (firstValues w z)
      (firstMotion X (firstValues w z)))
    (rank₁ : LinearIndependent ℂ X)
    (test₂ : R'.FixedLine) {Y : Observed (fun i : Higher w => w i.val)}
    (present₂ : ∀ p : MvPolynomial (Higher w) (firstField w z),
      Certificate R' Y (higherValues w z) p)
    (rank₂ : ∀ p r, FreeMod (Y.X r) ((present₂ p).prior.B r)) :
    AlgebraicIndependent comparisonField z :=
  (independent_split w z).mpr
    ⟨first_independent test₁ present₁ rank₁, criterion test₂ present₂ rank₂⟩

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
