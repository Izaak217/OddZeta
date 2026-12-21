module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticEntries

/-! # Independence of the finite word enumeration · v3.0.0

Composite index sets may admit different decidable equality
instances. The finite word sums are invariant under this choice.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic


open Module
open scoped Classical
open Period (Powers)

variable {U K V : Type} [Fintype U] [Field K] [AddCommGroup V] [Module K V]
    {P : Form K V}

/-- Changing the enumeration of the set of bounded words preserves
the shift property on a similitude locus. -/
theorem Form.shift_enum [FiniteDimensional K V] {x y : V} (h : P.ψ x y = 1)
    (N : ℕ) (entry : U → End K V →ₗ[K] K)
    (sep : ∀ m, (∀ i, entry i m = 0) → m = 0) {Ω : Set (End K V)}
    (sim : ∀ m ∈ Ω, ∃ a : K, ∀ u v, P.ψ (m u) (m v) = a * P.ψ u v) (g : End K V) :
    ∀ [_fin : Fintype (Powers U N)],
      (Words.monomials N entry (P.multiplier x y) (P.regular x y) (P.scale x y)).Shift Ω g := by
  let e : Fintype (Powers U N) := inferInstance
  intro fin
  have he : fin = e := Subsingleton.elim _ _
  subst fin
  exact P.words_shift h N entry sep sim g

/-- Scalar marking of raw entries induces the same comparison of padded
entries for any enumeration of the finite word list. -/
theorem Words.match_enum [CharZero K] {V₀ : Type} [AddCommGroup V₀] [Module ℚ V₀]
    {e₀ : U → End ℚ V₀ →ₗ[ℚ] ℚ} {e : U → End K V →ₗ[K] K}
    {μ₀ : End ℚ V₀ → ℚ} {μ : End K V → K}
    (h₀ : GeneralMotion.Regular μ₀) (s₀ : ∀ (a : ℚ) m, μ₀ (a • m) = a^2 * μ₀ m)
    (h : GeneralMotion.Regular μ) (s : ∀ (a : K) m, μ (a • m) = a^2 * μ m)
    {m₀ : End ℚ V₀} {m : End K V} (he : ∀ i, e i m = (e₀ i m₀ : K))
    (hμ : μ m = (μ₀ m₀ : K)) {N : ℕ} (j : Powers U N) :
    ∀ [_fin : Fintype (Powers U N)], (Words.monomials N e μ h s).padded j m =
      ((Words.monomials N e₀ μ₀ h₀ s₀).padded j m₀ : K) := by
  let e' : Fintype (Powers U N) := inferInstance
  intro fin
  have eq : fin = e' := Subsingleton.elim _ _
  subst fin
  exact Words.monomials_match h₀ s₀ h s he hμ j
end OddZeta.V3.Symplectic

#lint+ docBlameThm
