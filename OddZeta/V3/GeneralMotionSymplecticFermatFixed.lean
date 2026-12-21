module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticFermatJoin

/-! # Both uses of a fixed Fermat presentation · v3.0.0

The arithmetic characters and compared numerical columns can be
chosen before the coefficients. A fixed line is used only to pass
from a simultaneous presentation to the standalone Gamma criterion.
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

/-- A simultaneous choice of the synchronized character columns and
their comparison, before the finite list of old coefficients is known. -/
def Simultaneous (T : RowTheory Γ K) (B : IntermediateField ℚ ℂ) (N : ℕ) [NeZero N] : Prop :=
  ∀ (I : Type) [Fintype I] (d : I → Num N → ℤ) (M : ℤ),
    (∀ i j, 0 < M+d i j) →
    ∃ (χ : I × (ZMod N)ˣ → Γ → K) (v : I × (ZMod N)ˣ → ℂ),
      (∀ i, v (i,1) = GammaToric.period (fun j => M + d i j)) ∧
      ∀ (A : Type) [Fintype A] (c : A → B), ∃ P : Batch T d M c, P.χ = χ ∧ P.value = v

/-- Specialization to clearing a finite list for the next layer. -/
theorem Simultaneous.available (h : Simultaneous T B N) : Available T B N := by
  intro A I _ _ d M hp c
  obtain ⟨_,_,_,f⟩ := h I d M hp
  obtain ⟨P,_,_⟩ := f A c
  exact ⟨P⟩

/-- Specialization to the original one-coefficient-per-column
comparison, retaining the same split Frobenius data. -/
theorem Simultaneous.single (h : Simultaneous T B N) (fixed : T.FixedLine) :
    GammaToric.Available B N := by
  intro I _ d M hp
  obtain ⟨_,v,hv,f⟩ := h I d M hp
  refine ⟨v,hv,?_⟩
  intro c
  obtain ⟨P,_,he⟩ := f _ c
  rw [← he]
  exact ⟨{
    Γ := Γ
    K := K
    T := T
    old := P.old
    order := P.order
    diag := P.diag
    flag := P.flag
    χ := P.χ
    mult := P.mult
    nz := P.nz
    probe := P.probe
    compared := P.compared
    pair := P.pair
    fixed := fixed
  }⟩

end Fermat
end OddZeta.V3.Symplectic

#lint+ docBlameThm
