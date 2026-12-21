module

import Batteries.Tactic.Lint
public import OddZeta.V3.EllipticAffine
public import OddZeta.V3.PeriodCentral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Commutators of marked lifts on all curves · v3.0.0

Each curve has one vector per path. Its central coordinates are
indexed by unordered pairs, including the diagonal. The lifted
action is specified only for left multiplication by an element of
the simultaneous absolute kernel, which may be applied to any moved
row. On that kernel the commutator recovers the symmetric bracket
of the two first displacements.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Elliptic

open scoped commutatorElement

/-- One central coordinate per unordered pair of points of each curve. -/
abbrev Centre (K : Type) {I : Type} (J : I → Type) [∀ i, LinearOrder (J i)] :=
  ∀ i, Period.Triangle (J i) → K

variable {Γ K I : Type} [Group Γ] [Field K] {J : I → Type} [∀ i, LinearOrder (J i)]

/-- Cross term of the lifted action, with the second index designating a pole. -/
def cross (x y : Block K J) : Centre K J :=
  fun i b => Period.cross (x i) (y i) b.val.1 b.val.2

/-- Central displacement obtained by reversing the order of two lifts. -/
def bracket (x y : Block K J) : Centre K J :=
  fun i => Period.sector (x i) (y i)

/-- A bracket is precisely the difference of the two cross terms. -/
theorem bracket_eq (x y : Block K J) : bracket x y = cross x y - cross y x := rfl

/-- A central lift has no cross term in further left multiplication. -/
@[simp] theorem cross_zero (x : Block K J) : cross 0 x = 0 := by
  funext i b
  simp [cross, Period.cross, Period.area]

/-- Bilinearity in the first argument, additive part. -/
theorem bracket_add_left (x x' y : Block K J) :
    bracket (x+x') y = bracket x y + bracket x' y := by
  funext i b
  simp [bracket, Period.sector, Period.shift, Period.cross, Period.area]
  ring

/-- Bilinearity in the second argument, additive part. -/
theorem bracket_add_right (x y y' : Block K J) :
    bracket x (y+y') = bracket x y + bracket x y' := by
  funext i b
  simp [bracket, Period.sector, Period.shift, Period.cross, Period.area]
  ring

/-- Scalar multiplication in the first argument. -/
theorem bracket_smul_left (a : K) (x y : Block K J) :
    bracket (a • x) y = a • bracket x y := by
  funext i b
  simp [bracket, Period.sector, Period.shift, Period.cross, Period.area]
  ring

/-- Scalar multiplication in the second argument. -/
theorem bracket_smul_right (a : K) (x y : Block K J) :
    bracket x (a • y) = a • bracket x y := by
  funext i b
  simp [bracket, Period.sector, Period.shift, Period.cross, Period.area]
  ring

/-- Bracketing with the zero first displacement on the left. -/
@[simp] theorem bracket_zero_left (y : Block K J) : bracket 0 y = 0 := by
  simpa only [zero_smul] using bracket_smul_left 0 0 y

/-- Bracketing with the zero first displacement on the right. -/
@[simp] theorem bracket_zero_right (x : Block K J) : bracket x 0 = 0 := by
  simpa only [zero_smul] using bracket_smul_right 0 x 0

/-- The displacement law for one element fixing all compact absolute
systems, acting on a row already moved by an arbitrary group element. -/
def Lifted (ρ : Action Γ K I) (c : Γ → Block K J) (z : Γ → Centre K J) : Prop :=
  ∀ h ∈ kernel ρ, ∀ g, z (h*g) = z h + z g + cross (c h) (c g)

variable {ρ : Action Γ K I} {c : Γ → Block K J} {z : Γ → Centre K J}

omit [∀ i, LinearOrder (J i)] in
/-- Kernel commutators have no first displacement. -/
theorem Crossed.comm_zero (hc : Crossed ρ c) {g h : Γ}
    (hg : g ∈ kernel ρ) (hh : h ∈ kernel ρ) : c ⁅g,h⁆ = 0 := by
  rw [hc.comm g hh, sub_eq_zero]
  funext i j
  change ρ i g (c h i j) = c h i j
  rw [(mem_kernel ρ).mp hg]
  rfl

namespace Lifted

/-- Pure central elements translate every row by the same central vector. -/
theorem add (hz : Lifted ρ c z) {h : Γ} (hh : h ∈ kernel ρ) (h0 : c h = 0) (g : Γ) :
    z (h*g) = z h + z g := by rw [hz _ hh, h0, cross_zero, add_zero]

/-- The identity contributes no central displacement. -/
theorem one (hz : Lifted ρ c z) (hc : Crossed ρ c) : z 1 = 0 := by
  have h := hz.add ((kernel ρ).one_mem) hc.one 1
  rwa [one_mul, left_eq_add] at h

/-- The commutator is the actual central bracket on the compact kernel. -/
theorem comm (hz : Lifted ρ c z) (hc : Crossed ρ c) {g h : Γ}
    (hg : g ∈ kernel ρ) (hh : h ∈ kernel ρ) : z ⁅g,h⁆ = bracket (c g) (c h) := by
  have he := hz.add (kernel_comm g hh) (hc.comm_zero hg hh) (h*g)
  have hm : ⁅g,h⁆ * (h*g) = g*h := by simp [commutatorElement_def, mul_assoc]
  rw [hm, hz _ hg, hz _ hh] at he
  rw [bracket_eq, eq_sub_of_add_eq he.symm]
  abel

end Lifted

end OddZeta.V3.Elliptic

#lint+ docBlameThm
