module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionFractions
public import OddZeta.V3.BetaMotionPrimitive

/-! # Combining projected endpoints at all levels · v3.0.0

One point independence theorem per denominator serves every
primitive character of that denominator. Copies of the same
fraction on larger levels are all tested together.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

open scoped Classical

variable {Γ K I S : Type} [Group Γ] [Field K] [Algebra ℚ_[2] K] [CommGroup S]
    {q : I → ℕ} {J : I → Type} {π : Γ →* S} {τ : Γ →* Kˣ} {p : Γ → First K q J}

/-- The denominators of the fractions in the selected family. -/
abbrev Denominators (q : I → ℕ) (J : I → Type) :=
  Set.range (fun a : Fractions q J => a.val.den)

/-- The relevant primitive factor index of one fraction. -/
def denominator (a : Fractions q J) : Denominators q J := ⟨a.val.den,a,rfl⟩

/-- The factor and the complete projected point list for each denominator. -/
abbrev Factors (Γ K : Type) [Group Γ] [Field K] [Algebra ℚ_[2] K] (q : I → ℕ) (J : I → Type) :=
  ∀ d : Denominators q J, Primitive Γ K (Endpoints q J d.val)

/-- Comparison with the primitive factor for the entire block of one label. -/
abbrev Block (D : Characters π τ p) (A : Factors Γ K q J) (hq : ∀ i, 0 < q i)
    (a : Fractions q J) :=
  (A (denominator a)).Comparison (copiesEquiv hq a) (D.χ a) (fun g => regroup K q J (p g) a)

variable [Fintype I] [∀ i, Fintype (J i)] [CharZero K]

/-- Point independence for each denominator gives cohomological
independence in every equal-character block, with its original columns. -/
theorem Characters.independent (D : Characters π τ p) (A : Factors Γ K q J)
    (hq : ∀ i, 0 < q i) (C : ∀ a, Block D A hq a) (hA : ∀ d, (A d).Independent) :
    D.split.Independent := by
  intro a b u h
  exact (A (denominator a)).nonsplit (hA _) (copiesEquiv hq a).injective (C a) b u h
end OddZeta.V3.Beta

#lint+ docBlameThm
