module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticTower
public import OddZeta.V3.GeneralMotionSymplecticFermatExtend

/-! # Increasing genera over all complete Fermat periods · v3.0.0

The single simultaneous Fermat comparison supplies the initial
arithmetic profile. Only after the entire compact tower has been
tested is the coefficient field enlarged by algebraic recovery.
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

open GammaWeight (weight gamma exponent reading reading_exp reading_iff two_pi_mem Nonpole)
open GammaWeight.Dist (relativeLogs transfer_span log_relation logs_le)

namespace Selection

variable (S : Selection N)

/-- The selected power field has one arithmetic row for each finite
coefficient list, before the first compact genus is chosen. -/
theorem supports (hN : 2 ≤ N) (data : Available T B N) (g : ℕ) :
    Supports T (S.base B) g := by
  intro A _ target
  obtain ⟨row,all⟩ := S.rows hN data target (fun b => (target b).property)
  exact ⟨row,⊤,by simp,all g ⊤ (by simp)⟩

variable [Algebra ℚ_[2] K] [CharZero K] [IsAlgClosed K] {g : ℕ} {z : A → ℂ}

/-- Independence of an increasing tower over all complete beta values
and rational Gamma values of the initial level. -/
theorem over_full (hN : 2 ≤ N) (hp : (Real.pi : ℂ) ∈ B)
    (data : Available T B N) (fixed : T.FixedLine) (D : Tower T (S.base B) g z) :
    AlgebraicIndependent (full B N) z :=
  S.extend hp (D.independent (S.supports hN data g) fixed)

/-- All selected actual Gamma values join the subsequent compact
and path coordinates in a single independent family. -/
theorem joint (hN : 2 ≤ N) (hp : (Real.pi : ℂ) ∈ B)
    (data : Simultaneous T B N) (fixed : T.FixedLine) (D : Tower T (S.base B) g z) :
    AlgebraicIndependent B (Sum.elim z (gamma ∘ S.a)) := by
  apply (S.lower hN data fixed).sumElim_of_tower _ (S.over_full hN hp data.available fixed D)
  rintro _ ⟨i,rfl⟩
  have hm : gamma (S.a i) ∈ full B N :=
    IntermediateField.subset_adjoin B _ (show gamma (S.a i) ∈ values N from .inr (.inl ⟨_,rfl⟩))
  exact ⟨⟨_,hm⟩,rfl⟩

end Selection

end Fermat
end OddZeta.V3.Symplectic

#lint+ docBlameThm
