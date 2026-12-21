module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticFermatComplete
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! # Recovery of every complete coefficient and extension of scalars · v3.0.0

Only the selected powers require an arithmetic row. Algebraic
numbers, rational Gamma values and all complete Euler beta periods
at this level can be adjoined after proving independence over the
selected power field.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

namespace Fermat

open Period (OldRow Cyclic Powers moments PairClosed)
open GammaWeight (Num)
open GammaToric (symbol)
open scoped Classical

variable {Γ K I A : Type} [Group Γ] [Field K] {T : RowTheory Γ K}
    {B : IntermediateField ℚ ℂ} {N : ℕ} [NeZero N] [Fintype I]
    {d : I → Num N → ℤ} {M : ℤ} {c : A → B}

open GammaWeight (gamma Nonpole)

/-- The generators allow all algebraic factors, all Gamma arguments
at this denominator and every positive rational beta pair. -/
def values (N : ℕ) : Set ℂ :=
  {z | z ∈ AlgNumbers ∨ (∃ a : Num N, z = gamma a) ∨
    (∃ x : ℚ, Nonpole x ∧ x.den ∣ N ∧ z = Complex.Gamma (x : ℂ)) ∨
    ∃ x y : ℚ, 0 < x ∧ 0 < y ∧ x.den ∣ N ∧ y.den ∣ N ∧
      z = Complex.betaIntegral (x : ℂ) (y : ℂ)}

/-- Full old coefficient field used in the independence conclusion. -/
def full (B : IntermediateField ℚ ℂ) (N : ℕ) : IntermediateField B ℂ :=
  IntermediateField.adjoin B (values N)

namespace Selection

variable (S : Selection N)

/-- Every selected power lies in the full field. -/
theorem le_full (B : IntermediateField ℚ ℂ) : S.base B ≤ full B N := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  exact (full B N).pow_mem (IntermediateField.subset_adjoin B _
    (show gamma (S.a i) ∈ values N from .inr (.inl ⟨_,rfl⟩))) (2*N : ℕ)

/-- Every complete coefficient is algebraic over the field on
which simultaneous rows were constructed. -/
theorem full_le (hp : (Real.pi : ℂ) ∈ B) :
    full B N ≤ (algebraicClosure (S.base B) ℂ).restrictScalars B := by
  apply IntermediateField.adjoin_le_iff.mpr
  intro z hz
  apply mem_algebraicClosure_iff.mpr
  rcases hz with a | ⟨i,rfl⟩ | ⟨x,hx,hd,rfl⟩ | ⟨x,y,hx,hy,hd,he,rfl⟩
  · exact (mem_algebraicClosure_iff.mp a).tower_top (S.base B)
  · exact S.recovered hp i
  · exact S.rational hp hx hd
  · exact S.complete hp hx hy hd he

/-- Any subsequent algebraic independence over the selected power
field also holds over the whole field of complete coefficients. -/
theorem extend {J : Type*} {x : J → ℂ} (hp : (Real.pi : ℂ) ∈ B)
    (hx : AlgebraicIndependent (S.base B) x) : AlgebraicIndependent (full B N) x :=
  AlgebraicIndependent.of_ringHom_of_comp_eq
    (IntermediateField.inclusion (S.full_le hp)) (RingHom.id ℂ) hx.algebraicClosure
    (IntermediateField.inclusion_injective _) rfl

end Selection

end Fermat
end OddZeta.V3.Symplectic

#lint+ docBlameThm
