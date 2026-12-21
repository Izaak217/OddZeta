module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreEmbedding
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreDescent · v3.0.0

A single finite field of definition for the selected points on every
curve. Integral independence descends to every extension of this field
inside the complex numbers.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


open WeierstrassCurve IntermediateField
open scoped Classical

variable {I J : Type} {a : ℕ → ℕ} {F : IntermediateField ℚ ℂ}

/-- For all curves in a finite list, adjoin just their selected ordinates.
The abscissae, parameters and the marked points are already rational. -/
def fieldOf {J : I → Type} (p : I → ℕ) (l : ∀ i, J i → ℕ) :
    IntermediateField ℚ ℂ :=
  adjoin ℚ (Set.range (fun j : Σ i, J i => (ordinate (p j.1) (l j.1 j.2):ℂ)))

/-- The selected field really is a finite extension when the family is finite. -/
theorem fieldOf_finite {J : I → Type} [Finite I] [∀ i, Finite (J i)]
    {p : I → ℕ} {l : ∀ i, J i → ℕ} (hp : ∀ i, 1 < p i) (hl : ∀ i j, 1 < l i j) :
    FiniteDimensional ℚ (fieldOf p l) := by
  unfold fieldOf
  apply finiteDimensional_adjoin
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact (root (hp i) (hl i j)).property

/-- Every extension containing the selected field contains all ordinates. -/
theorem fieldOf_mem {J : I → Type} {p : I → ℕ} {l : ∀ i, J i → ℕ}
    (hF : fieldOf p l ≤ F) (i : I) (j : J i) :
    (ordinate (p i) (l i j):ℂ) ∈ F :=
  hF (subset_adjoin ℚ _ ⟨⟨i,j⟩,rfl⟩)

/-- The chosen square root descends to any intermediate field containing it. -/
theorem ordinate_sq_in (hp : 1 < p) (hl : 1 < l) (hv : (ordinate p l:ℂ) ∈ F) :
    (⟨(ordinate p l:ℂ),hv⟩ : F)^2 = (radicand p l:F) := by
  apply F.val.injective
  rw [map_pow,map_ratCast]
  exact ordinate_sq hp hl

/-- The path displacement in the point group over the field of definition. -/
def pathIn (hp : 1 < p) (hl : 1 < l) (hv : (ordinate p l:ℂ) ∈ F) : Points F p :=
  point hp hl (ordinate_sq_in hp hl hv) - marked F hp

/-- Scalar extension on the point group from the chosen field to ℂ. -/
def toComplex (F : IntermediateField ℚ ℂ) (p : ℕ) : Points F p →+ Points ℂ p :=
  Affine.Point.map (W' := (curve p).toAffine) F.val

/-- The chosen path over the smaller field has its prescribed complex image. -/
theorem pathIn_eq (hp : 1 < p) (hl : 1 < l) (hv : (ordinate p l:ℂ) ∈ F) :
    toComplex F p (pathIn hp hl hv) = positivePath hp hl := by
  rw [pathIn,positivePath,map_sub]
  congr 1

/-- Integral independence in every field of definition. This form is
suited to the finitely generated Mordell–Weil group on each finite extension. -/
theorem Sparse.independent_in (H : Sparse p a) (hp : 1 < p) (ho : Odd p)
    (hc : ∀ i, a i ≡ 1 [MOD p-1]) {f : J → ℕ} (hf : Function.Injective f)
    (hv : ∀ j, (ordinate p (a (f j)):ℂ) ∈ F) :
    LinearIndependent ℤ (fun j => pathIn hp (H.prime (f j)).one_lt (hv j)) := by
  apply LinearIndependent.of_comp (toComplex F p).toIntLinearMap
  have he : (toComplex F p).toIntLinearMap ∘
      (fun j => pathIn hp (H.prime (f j)).one_lt (hv j)) =
      (fun i => positivePath hp (H.prime i).one_lt) ∘ f := by
    funext j
    exact pathIn_eq _ _ _
  rw [he]
  exact independent_iff.mp ((H.positive_paths hp ho hc).comp f hf)


end OddZeta.V3.Legendre

#lint+ docBlameThm
