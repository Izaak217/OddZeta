module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreOrdinary
public import OddZeta.V3.LegendreCMTransfer
public import OddZeta.V3.CMTest
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreGeometric · v3.0.0

Pass from pure CM period coefficients to the Gamma pair after the
solvable geometric tests.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


open Forms Forms.Abel Beta Period
open scoped Classical

namespace Shared

variable {B : IntermediateField ℚ ℂ} {x : Fin 2 → ℂ}

/-- The CM tests are taken on the actual two pure periods x. Only an
algebraic change between these and the Gamma entries is required. -/
structure Common (B : IntermediateField ℚ ℂ) (x : Fin 2 → ℂ) : Prop where
  /-- The initial field contains the algebraic scalars. -/
  alg : algebraicClosure ℚ ℂ ≤ B
  /-- It also contains the Tate period. -/
  tate : 2*(Real.pi:ℂ)*Complex.I ∈ B
  /-- CM powers satisfy the joint finite fixed-line tests. -/
  cm : ∀ N, Nonempty (CM.Cover B x N)
  /-- CM entries algebraic over the two Gamma values. -/
  forward : ∀ a, IsAlgebraic (generated B gammaPair) (x a)
  /-- Gamma values algebraic over the CM entries. -/
  backward : ∀ a, IsAlgebraic (generated B x) (gammaPair a)

/-- Joint independence of the Gamma entries over the initial field. -/
theorem Common.gamma (C : Common B x) : AlgebraicIndependent B gammaPair :=
  transfer (CM.independent x C.cm) C.forward

variable {I : Type} {J : I → Type} [∀ i, LinearOrder (J i)]
    [Fintype I] [∀ i, Fintype (J i)] {D : Samples J}

/-- Geometric tests on the chosen Legendre family with coefficients
over the two pure CM periods, before the Gamma change of variables. -/
def Geometry (B : IntermediateField ℚ ℂ) (x : Fin 2 → ℂ) (D : Samples J) : Prop :=
  ∀ N (d : Slice I (Period.Affine J) N → (generated B x).restrictScalars ℚ),
    Nonempty (GeometricTest D.M (pathValues D) N d)

/-- Joint independence of the actual three-kind table with the Gamma
pair adjoined. Geometric coefficient tests use only the CM periods. -/
theorem Common.legs (C : Common B x) (data : Geometry B x D) :
    AlgebraicIndependent (generated B gammaPair) D.numbers := by
  let L := generated B x
  have hL : algebraicClosure ℚ ℂ ≤ L.restrictScalars ℚ :=
    fun _ hx => L.algebraMap_mem (⟨_,C.alg hx⟩ : B)
  have ht : 2*(Real.pi:ℂ)*Complex.I ∈ L.restrictScalars ℚ :=
    L.algebraMap_mem (⟨_,C.tate⟩ : B)
  apply tower _ C.backward
  exact joint_legendre D hL ht data

/-- The whole finite independent list, including the two Gamma entries. -/
theorem Common.joint (C : Common B x) (data : Geometry B x D) :
    AlgebraicIndependent B (Sum.elim D.numbers gammaPair) := by
  apply C.gamma.sumElim_of_tower _ (C.legs data)
  rintro _ ⟨a,rfl⟩
  exact ⟨⟨gammaPair a,IntermediateField.subset_adjoin B _ ⟨a,rfl⟩⟩,rfl⟩

/-- Geometric data on one basis, with independence modulo torsion
supplied to the construction. -/
def OnBasis (B : IntermediateField ℚ ℂ) (x : Fin 2 → ℂ) (s : D.Selection) : Prop :=
  (∀ i, IndependentModTorsion (fun j : s.S i => Forms.Abel.marked (D.hm i) (D.t i j))) →
    Geometry B x (D.restrict s.S)

/-- Exact rank formula for arbitrary dependent lists, with all four
complete readings and both ordinary coordinates. No third-kind
reading is asserted for dependent points. -/
theorem Common.ordinary (C : Common B x) (D : Samples J)
    (data : OnBasis B x D.select) :
    Algebra.trdeg B (generated B (D.complete gammaPair)) =
      ↑(2 + ∑ i, (3 + 2*pointRank (D.hm i) (D.t i)) : ℕ) := by
  have hi := C.legs (data D.select.points)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using
    D.select.rank C.alg C.tate C.gamma hi

end Shared


end OddZeta.V3.Legendre

#lint+ docBlameThm
