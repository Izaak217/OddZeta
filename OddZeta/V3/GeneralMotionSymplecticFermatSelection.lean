module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticFermatFixed
public import OddZeta.V3.GeneralMotionSymplecticFermatRows
public import OddZeta.V3.GammaToricRank

/-! # A solvable coefficient field for the whole Gamma level · v3.0.0

Choose a basis among the actual numerator weights. The field used
for clearing contains their even powers. The remaining entries will
be recovered algebraically, without any extra row hypothesis.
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

open GammaWeight (weight gamma exponent)

/-- A finite independent sublist spanning every weight at this level. -/
structure Selection (N : ℕ) [NeZero N] where
  /-- Labels of an independent sublist. -/
  I : Type
  /-- The selected list is finite. -/
  [finite : Fintype I]
  /-- Actual numerators, not virtual linear combinations. -/
  a : I → Num N
  /-- Independence of the selected weights. -/
  independent : LinearIndependent ℚ (weight ∘ a)
  /-- No remaining numerator adds a new direction. -/
  span : Submodule.span ℚ (Set.range (weight ∘ a)) =
    Submodule.span ℚ (Set.range (weight (N := N)))

attribute [instance] Selection.finite

/-- Such a sublist exists, including the zero-rank level. -/
theorem selection (N : ℕ) [NeZero N] : Nonempty (Selection N) := by
  obtain ⟨J,e,he,hs,hli⟩ := exists_linearIndependent' ℚ (weight (N := N))
  let : Fintype J := Fintype.ofInjective e he
  exact ⟨⟨J,e,hli,hs⟩⟩

namespace Selection

variable (S : Selection N)

/-- The chosen even powers generate the actual coefficient field. -/
def base (B : IntermediateField ℚ ℂ) : IntermediateField B ℂ :=
  IntermediateField.adjoin B (Set.range fun i => gamma (S.a i) ^ (2*N))

/-- A common old row suffices for an arbitrary finite coefficient
test in this field, even when later places use different subgroups. -/
theorem rows {L : Type} [Field L] [Algebra L ℂ] [Fintype A]
    (hN : 2 ≤ N) (data : Available T B N) (target : A → L)
    (mem : ∀ b, algebraMap L ℂ (target b) ∈ S.base B) :
    ∃ row : OldRow T target, ∀ g (H : Subgroup Γ), H.index ≠ 0 →
      Nonempty (Profile g H row.r) := by
  apply Fermat.rows hN data (GammaToric.gamma_weights S.a S.independent) target
  simp only [GammaToric.period,GammaWeight.beta_monomial]
  exact mem

/-- With the fixed line, this same presentation also proves independence
of the selected unpowered values. -/
theorem lower (hN : 2 ≤ N) (data : Simultaneous T B N) (fixed : T.FixedLine) :
    AlgebraicIndependent B (gamma ∘ S.a) :=
  GammaToric.gamma_lower hN (data.single fixed) S.a S.independent

end Selection

end Fermat
end OddZeta.V3.Symplectic

#lint+ docBlameThm
