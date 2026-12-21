module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchElimination

/-! # Synthesis (3) for every finite set of primitive damped indices · v3.0.0

The argument separates two arithmetic inputs. The kernels of the two low-order column
maps must have values in the benchmark field. For the lower bound one must prove joint
independence of the selected coordinates together with the regular ones. No upper-bound
input can give the lower bound on its own.
-/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open scoped Classical
open MvPolynomial

/-- The unconditionally retained part of the index *selection rule*. The independence
of this part still needs the arithmetic argument. -/
def regularPart (J : Finset Index) : Finset Index := J.filter Index.Regular

/-- The endpoint columns of the given weight in the specified finite set. -/
def lowPart (J : Finset Index) (n : ℕ) : Finset Index := J.filter (·.Low n)

/-- Actual coordinates on a finite set. -/
def entries (J : Finset Index) (i : J) : ℂ := i.val.value

/-- Retain the original label of a filtered index. -/
def original {J : Finset Index} {P : Index → Prop} [DecidablePred P]
    (i : J.filter P) : J :=
  ⟨i.val, (Finset.mem_filter.mp i.property).1⟩

variable {V W : Type} [AddCommGroup V] [Module AlgNumbers V]
  [AddCommGroup W] [Module AlgNumbers W]
  {J : Finset Index} {M₁ : lowPart J 1 → V} {M₂ : lowPart J 2 → W}

/-- The number of new entries predicted by the two low-order column maps. -/
def newCount (J : Finset Index) (M₁ : lowPart J 1 → V) (M₂ : lowPart J 2 → W) : ℕ :=
  (regularPart J).card + (columnRank M₁ + columnRank M₂)

/-- Keep all regular indices and one representative per chosen low-order basis column.
Each of these labels belongs to the original finite set. -/
def selected (A : Selection M₁) (B : Selection M₂) :
    regularPart J ⊕ Fin (columnRank M₁) ⊕ Fin (columnRank M₂) → J :=
  Sum.elim (fun i => original (J := J) (P := Index.Regular) i)
    (Sum.elim (fun r => original (J := J) (P := fun i => i.Low 1) (A.pick r))
      (fun r => original (J := J) (P := fun i => i.Low 2) (B.pick r)))

/-- Upper-bound reduction on the actual entries of the requested finite set.
The only extra constant is the proven exceptional cubic. -/
theorem affine_entries (A : Selection M₁) (B : Selection M₂)
    (h₁ : KernelLands M₁ (entries (lowPart J 1)))
    (h₂ : KernelLands M₂ (entries (lowPart J 2))) (i : J) :
    AffineAt (entries J ∘ selected A B) (entries J i) := by
  rcases i.val.cases with hr | h | h | hc
  · let j : regularPart J := ⟨i.val, Finset.mem_filter.mpr ⟨i.property, hr⟩⟩
    exact AffineAt.coordinate (entries J ∘ selected A B) (.inl j)
  · let j : lowPart J 1 := ⟨i.val, Finset.mem_filter.mpr ⟨i.property, h⟩⟩
    obtain ⟨c, hc⟩ := A.reduce h₁ j
    exact AffineAt.of_combination (fun r => .inr (.inl r)) c hc
  · let j : lowPart J 2 := ⟨i.val, Finset.mem_filter.mpr ⟨i.property, h⟩⟩
    obtain ⟨c, hc⟩ := B.reduce h₂ j
    exact AffineAt.of_combination (fun r => .inr (.inr r)) c hc
  · exact AffineAt.constant _ (i.val.cubic_mem hc)

/-- Numerical upper bound as a field equality, without invoking the fixed-line test. -/
theorem adjoin_entries (A : Selection M₁) (B : Selection M₂)
    (h₁ : KernelLands M₁ (entries (lowPart J 1)))
    (h₂ : KernelLands M₂ (entries (lowPart J 2))) :
    IntermediateField.adjoin comparisonField (Set.range (entries J)) =
      IntermediateField.adjoin comparisonField (Set.range (entries J ∘ selected A B)) :=
  adjoin_selected (affine_entries A B h₁ h₂)

/-- Formula (3) from the two kernel comparisons and joint independence after selection.
The basis may be chosen entirely inside the requested finite set. -/
theorem trdeg_entries (A : Selection M₁) (B : Selection M₂)
    (h₁ : KernelLands M₁ (entries (lowPart J 1)))
    (h₂ : KernelLands M₂ (entries (lowPart J 2)))
    (hl : AlgebraicIndependent comparisonField (entries J ∘ selected A B)) :
    Algebra.trdeg comparisonField (IntermediateField.adjoin comparisonField (Set.range (entries J))) =
      (newCount J M₁ M₂ : Cardinal) := by
  rw [trdeg_selected hl (affine_entries A B h₁ h₂)]
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, newCount]

/-- The full ideal on the original indexed entries has affine generators over the
benchmark, with coefficients of the selected variables in the algebraic numbers. -/
theorem relations_entries (A : Selection M₁) (B : Selection M₂)
    (h₁ : KernelLands M₁ (entries (lowPart J 1)))
    (h₂ : KernelLands M₂ (entries (lowPart J 2)))
    (hl : AlgebraicIndependent comparisonField (entries J ∘ selected A B)) :
    ∃ a : J → comparisonField,
      ∃ c : J → (regularPart J ⊕ Fin (columnRank M₁) ⊕ Fin (columnRank M₂)) → AlgNumbers,
      (∀ i, entries J i = (a i : ℂ) + ∑ t, c i t • entries J (selected A B t)) ∧
      RingHom.ker (aeval (R := comparisonField) (entries J)) =
        Ideal.span (Set.range (fun i => X i - rename (selected A B)
          (affinePolynomial (a i) (c i)))) :=
  ideal_selected hl (affine_entries A B h₁ h₂)

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
