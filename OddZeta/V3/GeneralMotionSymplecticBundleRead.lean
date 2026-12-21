module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticBundleFlag
public import OddZeta.V3.GeneralMotionSymplecticInterpolation
public import OddZeta.V3.PeriodFibre

/-! # Reading the affine entries from the raw bundle · v3.0.0

The path boundary is fixed at one before applying each chart. The
result is an affine polynomial of the single raw representation.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Perfect)

variable {Γ K V J : Type} [Group Γ] [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder J] {ρ : Γ →* End K V} {τ : Γ →* Kˣ} {p : Γ → J → V}
    {P : Form K V}

open GeneralMotion (Regular PolynomialMap)

namespace Bundle

/-- Simultaneous marked unit paths in the direct sum. -/
def unit (K V J : Type) [Field K] [AddCommGroup V] [LinearOrder J] :
    Bundle K V J := (0,fun _ => (1,0,0))

/-- Read each compact path component and each raw puncture. -/
def read (K V J : Type) [Field K] [AddCommGroup V] [Module K V] [LinearOrder J] :
    End K (Bundle K V J) →ₗ[K] ((J → V) × (Pole J → K)) where
  toFun M :=
    (fun j => ((M (unit K V J)).2 j).2.1,
      fun b => ((M (unit K V J)).2 b.val.1).2.2 ⟨b.val.2,b.property⟩)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

variable {I : Type} (e : V ≃ₗ[K] (I → K)) (C : Charts K I J)

/-- The affine arithmetic column as a function of the ambient matrix. -/
def array (M : End K (Bundle K V J)) : Affine I J → K :=
  C.move 1 (flatten e (read K V J M))

/-- The chart reading is an affine polynomial on the entire matrix space. -/
theorem regular : PolynomialMap K (array e C) := by
  let L := C.linear.toLinearMap.comp ((flatten e).toLinearMap.comp (read K V J))
  have ht := (PolynomialMap.const (C.move 1 0)).add (PolynomialMap.linear L)
  have he : array e C = fun m => C.move 1 0 + L m := funext fun _ => C.affine _
  rw [he]
  exact ht

/-- The raw path readout on an arithmetic element is the ordered
list of first and central coordinates used in the displacement argument. -/
theorem raw (G : Geometry P ρ τ p) (s : Γ) :
    read K V J (G.bundle s) = (p s,G.raw s) := by
  refine Prod.ext (funext fun j => ?_) rfl
  change (G.row j s (1,0,0)).2.1 = p s j
  rw [G.marked]

/-- The chart evaluation agrees exactly at every arithmetic element. -/
theorem array_eq (G : Geometry P ρ τ p) (s : Γ) :
    array e C (G.bundle s) = G.column e C s := by
  rw [array,raw]
  rfl

open scoped Classical
open Period (Powers moments)

/-- All bounded mixed moments are regular in the raw representation. -/
theorem moment [Fintype I] [Fintype J] {N : ℕ} (d : Powers (Affine I J) N) :
    Regular (fun m => moments N (array e C m) d) := by
  apply Regular.prod Finset.univ (fun i m => array e C m i ^ (d.val i).val)
  intro i _
  exact (regular e C (LinearMap.proj i)).pow _

end Bundle
end OddZeta.V3.Symplectic

#lint+ docBlameThm
