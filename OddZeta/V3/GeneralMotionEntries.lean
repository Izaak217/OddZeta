module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionPolynomial
public import OddZeta.V3.GeneralMotionWords
import Mathlib.Tactic.Abel

/-! # Polynomial entries of the first commutator · v3.0.0

The same variable arithmetic element is used to move two different
kernel translations. Its only variable inputs are the forward and
inverse old matrices and the compact matrix.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

open Module

variable {Γ K A V X Z : Type} [Group Γ] [Field K] [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] [AddCommGroup X] [Module K X]
    [AddCommGroup Z] [Module K Z]

/-- The matrix coordinates in the old and compact sign test. -/
abbrev Entry (A : Type) (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  A × A × End K V

namespace Entry

variable (σ : Γ →* A) {ρ : Γ →* End K V} {R : Γ →* End K X} (C : Copies ρ R)

/-- Forward old word in the free matrix coordinates. -/
def forward (g : Γ) (u : Entry A K V) := u.1 * σ g * u.2.1 * σ g⁻¹

/-- Inverse old word without any division in the matrix algebra. -/
def backward (g : Γ) (u : Entry A K V) := σ g * u.1 * σ g⁻¹ * u.2.1

/-- The change of a fixed compact displacement under the variable linear action. -/
def move (x : X) (u : Entry A K V) := C.op u.2.2 x - x

omit [Algebra K A] in
/-- Evaluate the old word at an arithmetic point. -/
theorem forward_apply (g h : Γ) :
    forward σ g (σ h,σ h⁻¹,ρ h) = σ (word h g) := by
  simp only [forward,word,map_mul]

omit [Algebra K A] in
/-- Evaluate the inverse word at an arithmetic point. -/
theorem backward_apply (g h : Γ) :
    backward σ g (σ h,σ h⁻¹,ρ h) = σ (word h g)⁻¹ := by
  simp only [backward,word,mul_inv_rev,inv_inv,map_mul,mul_assoc]

omit [Algebra K A] in
/-- The old commutator disappears at the prescribed sign. -/
theorem forward_sign (g : Γ) : forward σ g (1,1,(-1 : End K V)) = 1 := by
  simp only [forward,one_mul,mul_one,← map_mul,mul_inv_cancel,map_one]

omit [Algebra K A] in
/-- Likewise for its inverse. -/
theorem backward_sign (g : Γ) : backward σ g (1,1,(-1 : End K V)) = 1 := by
  simp only [backward,mul_one,← map_mul,mul_inv_cancel,map_one]

omit [Algebra K A] in
/-- The compact displacement at the prescribed sign is minus twice the original. -/
theorem move_sign (x : X) : move C x ((1 : A),1,-1) = (-2 : K) • x := by
  simp only [move,map_neg,C.unit,LinearMap.neg_apply,one_apply_eq_self,neg_smul,two_smul]
  abel

/-- Regularity of the compact displacement. -/
theorem move_poly (x : X) : PolynomialMap K (move (A := A) C x) := by
  let ev : End K X →ₗ[K] X :=
    { toFun := fun M => M x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L := LinearMap.snd K A (A × End K V)
  let M := (LinearMap.snd K A (End K V)).comp L
  exact (PolynomialMap.linear (ev.comp (C.op.comp M))).sub (.const x)

variable [FiniteDimensional K A]

/-- Regularity of the original old word. -/
theorem forward_poly (g : Γ) : PolynomialMap K (forward (K := K) (V := V) σ g) := by
  have h := PolynomialMap.linear (LinearMap.fst K A (A × End K V))
  have k := PolynomialMap.linear ((LinearMap.fst K A (End K V)).comp
    (LinearMap.snd K A (A × End K V)))
  exact ((h.mul (.const (σ g))).mul k).mul (.const (σ g⁻¹))

/-- Regularity of its inverse. -/
theorem backward_poly (g : Γ) : PolynomialMap K (backward (K := K) (V := V) σ g) := by
  have h := PolynomialMap.linear (LinearMap.fst K A (A × End K V))
  have k := PolynomialMap.linear ((LinearMap.fst K A (End K V)).comp
    (LinearMap.snd K A (A × End K V)))
  exact (((PolynomialMap.const (σ g)).mul h).mul (.const (σ g⁻¹))).mul k

end Entry
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
