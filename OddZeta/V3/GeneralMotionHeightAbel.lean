module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionHeightGram
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Abel

/-! # Nonconstant endomorphism images of the doubled Abel map · v3.0.0

Treat the actual group of geometric points before quotienting by
torsion. Doubling the Abel differences suffices since the integral
basis of geometric endomorphisms is independent. No torsion-free
assumption on the group of algebraic points is needed.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.GeneralMotion

namespace Height


variable {I T X U : Type} [Fintype I] [AddCommGroup X] [AddCommGroup U]

/-- Geometric data on the hyperelliptic curve, in the group of actual points. -/
structure Abel (I T X : Type) [Fintype I] [AddCommGroup X] where
  /-- The Abel map relative to the chosen base point. -/
  a : T → X
  /-- The hyperelliptic involution. -/
  inv : T → T
  /-- All fibres of the degree-two map are linearly equivalent. -/
  fibres : ∀ t u, a t + a (inv t) = a u + a (inv u)
  /-- Differences of Abel images generate the Jacobian. -/
  generate : AddSubgroup.closure (Set.range (fun p : T × T => a p.1 - a p.2)) = ⊤
  /-- The geometric endomorphisms of the integral basis. -/
  e : I → X →+ X
  /-- Faithfulness of these morphisms on geometric points. -/
  independent : LinearIndependent ℤ e

namespace Abel

variable (A : Abel I T X)

/-- The divisor class of a point minus its conjugate under the involution. -/
def delta (t : T) : X := A.a t - A.a (A.inv t)

/-- The endomorphism with the given integral coefficients. -/
def map (z : I → ℤ) : X →+ X := ∑ i, z i • A.e i

/-- Differences of the geometric classes equal twice the Abel differences. -/
theorem difference (t u : T) : A.delta t - A.delta u = (2 : ℤ) • (A.a t - A.a u) := by
  have he : A.a (A.inv t) = A.a u + A.a (A.inv u) - A.a t :=
    eq_sub_of_add_eq' (A.fibres t u)
  rw [delta,delta,he,two_zsmul]
  abel

/-- Every nonzero integral combination is nonconstant on the doubled Abel classes. -/
theorem nonconstant {z : I → ℤ} (hz : z ≠ 0) :
    ∃ t u, A.map z (A.delta t) ≠ A.map z (A.delta u) := by
  by_contra! he
  have hk : (⊤ : AddSubgroup X) ≤ ((2 : ℤ) • A.map z).ker := by
    rw [← A.generate]
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨⟨t,u⟩,rfl⟩
    have h := sub_eq_zero.mpr (he t u)
    rw [← map_sub,A.difference,map_zsmul] at h
    exact h
  have hzero : (2 : ℤ) • A.map z = 0 := by
    apply AddMonoidHom.ext
    intro v
    exact hk (AddSubgroup.mem_top v)
  rw [map,Finset.smul_sum] at hzero
  simp only [← mul_smul] at hzero
  exact hz (funext fun i => (mul_eq_zero.mp
    (Fintype.linearIndependent_iff.mp A.independent _ hzero i)).resolve_left (by decide))

/-- The integral combinations evaluated in a quotient of the group of points. -/
theorem evaluate (π : X →+ U) (z : I → ℤ) (t : T) :
    π (A.map z (A.delta t)) = combine (fun i => π (A.e i (A.delta t))) z := by
  simp only [map,AddMonoidHom.coe_finsetSum,Finset.sum_apply,AddMonoidHom.smul_apply,map_sum,map_zsmul,combine]

end Abel

end Height
end OddZeta.V3.GeneralMotion

#lint+ docBlameThm
