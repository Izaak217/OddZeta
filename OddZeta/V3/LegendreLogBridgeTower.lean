module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreLogBridgeTranslations
public import OddZeta.V3.LegendreCMTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Legendre logarithmic quotient · v3.0.3

A coefficient step is certified by a family free after adjoining
all algebraic logarithms and by algebraicity of the remaining values
over the smaller field with that same family. The family may be infinite.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre.LogBridge

open Lerch Lerch.Primitive
open scoped Classical TensorProduct

open Beta

/-- Successive extensions from the logarithmic benchmark. Each witness
concerns the new observations, never their independence from the
specific elliptic table to be tested later. -/
inductive Tower : IntermediateField ℚ ℂ → Prop
  /-- Start after adjoining the actual order-one rows. -/
  | start : Tower baseField
  /-- Higher weights, double sums, Gamma or compact path columns may be
  inserted separately. Algebraic extensions alone use the empty family. -/
  | step {E F : IntermediateField ℚ ℂ} {A : Type} (prev : Tower E) (inc : E ≤ F)
      (w : A → ℂ) (free : AlgebraicIndependent (generated E reading) w)
      (omitted : ∀ z ∈ F, IsAlgebraic (generated E w) z) : Tower F

variable {E F : IntermediateField ℚ ℂ} {I : Type}

/-- The full old logarithmic field is retained throughout the tower. -/
theorem Tower.le (h : Tower E) : baseField ≤ E := by
  induction h with
  | start => exact le_rfl
  | step _ inc _ _ _ ih => exact ih.trans inc

/-- Common algebraic coefficients in the old field. -/
theorem Tower.alg (h : Tower E) : AlgNumbers ≤ E :=
  (algebraics_le_comparison.trans comparison_le).trans h.le

/-- Branch changes are always old. -/
theorem Tower.tate (h : Tower E) : tau ∈ E := h.le (comparison_le tau_mem_comparison)

/-- Independence persists across one stage by exchanging the order
of the two families and then adjoining algebraic elements. -/
theorem exchange {A : Type} (x : I → V) (hx : AlgebraicIndependent E (reading ∘ x))
    {w : A → ℂ} (hw : AlgebraicIndependent (generated E reading) w)
    (ha : ∀ z ∈ F, IsAlgebraic (generated E w) z) :
    AlgebraicIndependent F (reading ∘ x) := by
  have h : AlgebraicIndependent E (Sum.elim w (reading ∘ x)) := by
    apply hx.sumElim_of_tower _ hw
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨reading (x i),IntermediateField.subset_adjoin E _ ⟨x i,rfl⟩⟩,rfl⟩
  have hh : AlgebraicIndependent E (Sum.elim (reading ∘ x) w) := by
    have he : Sum.elim (reading ∘ x) w =
        Sum.elim w (reading ∘ x) ∘ Equiv.sumComm _ _ := by
      funext i
      cases i <;> rfl
    rw [he]
    exact h.comp _ (Equiv.sumComm _ _).injective
  have hi : AlgebraicIndependent (generated E w) (reading ∘ x) :=
    IntermediateField.algebraicIndependent_adjoin_iff.mpr
      (AlgebraicIndependent.sumElim_iff.mp hh).2
  let U := (algebraicClosure (generated E w) ℂ).restrictScalars ℚ
  have hle : F ≤ U := fun _ hz => mem_algebraicClosure_iff.mpr (ha _ hz)
  let : Algebra F U := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower F U ℂ := .of_algebraMap_eq fun _ => rfl
  have hu : AlgebraicIndependent U (reading ∘ x) := hi.algebraicClosure
  exact hu.restrictScalars (algebraMap F U).injective

/-- The Kummer comparison survives the entire coefficient tower. -/
theorem Tower.independent (h : Tower E) (t : Comparison) [Fintype I] {x : I → V}
    (hi : LinearIndependent AlgNumbers (prior.mkQ ∘ x)) :
    AlgebraicIndependent E (reading ∘ x) := by
  induction h with
  | start => exact t.independent hi
  | step _ _ _ hw ha ih => exact exchange x ih hw ha

/-- Addition of known branch corrections does not change independence.
The affine equality here is derived by direct field membership. -/
theorem Tower.corrected (h : Tower E) (t : Comparison) [Fintype I] {x : I → V}
    (hi : LinearIndependent AlgNumbers (prior.mkQ ∘ x)) {z : I → ℂ}
    (hz : ∀ a, z a - reading (x a) ∈ known) : AlgebraicIndependent E z := by
  apply Shared.transfer (h.independent t hi)
  intro i
  let K := generated E z
  have ht : z i - reading (x i) ∈ K := K.algebraMap_mem (⟨_,h.le (known_mem _ (hz i))⟩ : E)
  have hu : z i ∈ K := IntermediateField.subset_adjoin E _ ⟨i,rfl⟩
  have hv : reading (x i) ∈ K := by simpa only [sub_sub_cancel] using K.sub_mem hu ht
  exact isAlgebraic_algebraMap (⟨_,hv⟩ : K)

end OddZeta.V3.Legendre.LogBridge
end

#lint+ docBlameThm
