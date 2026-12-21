module

import Batteries.Tactic.Lint
public import OddZeta.V3.QuotientSelector
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.QuotientCubicRows · v3.0.0

For three circular layers remove the free top correction by one
linear functional. Four unknown coefficients remain, and the fifth
entry of every column is a quadratic in the sampling index.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Quotient.Obstruction.Cubic

open Polynomial Finset

open Filter

open Minor

/-- A five-dimensional vector of three even and three odd jets with
one top-layer direction removed. -/
abbrev Five := Fin 5 → ℂ

/-- Two target components at each of the first two layers and the
single compatible component at the top. -/
structure Data where
  /-- First even coordinate. -/
  u : ℂ
  /-- First odd coordinate. -/
  v : ℂ
  /-- The first two coordinates are not both zero. -/
  nz : u + v ≠ 0
  /-- Second even coordinate. -/
  e : ℂ
  /-- Second odd coordinate. -/
  o : ℂ
  /-- Remaining component of the last jet. -/
  t : ℂ

/-- One translated monomial, after removal of its nonzero phase. -/
def pulse (D : Data) (p : ℕ) (z : ℂ) : Five :=
  if p % 2 = 0 then ![1,0,z,0,D.u*z^2] else ![0,1,0,z,-D.v*z^2]

/-- The fixed target. -/
def target (D : Data) : Five := ![D.u,D.v,D.e,D.o,D.t]

/-- Symmetric component of the jets at the two nodes. -/
def symm (D : Source ℂ) (χ : Bool → ℂ) (j : ℕ) : ℂ[X] →ₗ[ℂ] ℂ :=
  χ false • jet D.a j + χ true • jet (-D.a) j

/-- Antisymmetric component of the jets at the two nodes. -/
def antisymm (D : Source ℂ) (χ : Bool → ℂ) (j : ℕ) : ℂ[X] →ₗ[ℂ] ℂ :=
  χ false • jet D.a j - χ true • jet (-D.a) j

/-- Values of the target A after elimination of the top freedom. -/
def coordinates (D : Source ℂ) (χ : Bool → ℂ) (hc : χ false ≠ 0) : Data where
  u := symm D χ 0 D.A
  v := antisymm D χ 0 D.A
  nz := by
    simp only [symm, antisymm, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, jet_zero]
    rw [show χ false * D.A.eval D.a + χ true * D.A.eval (-D.a) +
      (χ false * D.A.eval D.a - χ true * D.A.eval (-D.a)) =
      2 * (χ false * D.A.eval D.a) by ring]
    exact mul_ne_zero (by norm_num) (mul_ne_zero hc (D.target true))
  e := symm D χ 1 D.A
  o := antisymm D χ 1 D.A
  t := symm D χ 0 D.A * symm D χ 2 D.A - antisymm D χ 0 D.A * antisymm D χ 2 D.A

/-- Projection to the five coordinates. -/
def project (D : Source ℂ) (χ : Bool → ℂ) : ℂ[X] →ₗ[ℂ] Five :=
  LinearMap.pi ![symm D χ 0, antisymm D χ 0, symm D χ 1, antisymm D χ 1,
    symm D χ 0 D.A • symm D χ 2 - antisymm D χ 0 D.A • antisymm D χ 2]

/-- Direct formula for the five projected coordinates. -/
theorem project_apply (D : Source ℂ) (χ : Bool → ℂ) (P : ℂ[X]) :
    project D χ P = ![symm D χ 0 P, antisymm D χ 0 P, symm D χ 1 P, antisymm D χ 1 P,
      symm D χ 0 D.A * symm D χ 2 P - antisymm D χ 0 D.A * antisymm D χ 2 P] := by
  funext i
  fin_cases i <;> simp [project]

/-- The optional last-layer line is annihilated identically. -/
theorem project_last (D : Source ℂ) (χ : Bool → ℂ) :
    project D χ (circle ℂ 2 * D.B) = 0 := by
  have hl {a : ℂ} (ha : a^2 = -1) (j : ℕ) (hj : j < 2) :
      jet a j (circle ℂ 2 * D.B) = 0 := by
    rw [← shiftedJet_unshifted, shiftedJet_low ha _ hj]
  have ht {a : ℂ} (ha : a^2 = -1) :
      jet a 2 (circle ℂ 2 * D.B) =
        (-2:ℂ)^2 * ((2:ℕ).factorial:ℂ) * D.B.eval a := by
    rw [← shiftedJet_unshifted, shiftedJet_last ha]
  have hp : D.A.eval D.a = D.scale * D.a * D.B.eval D.a := D.profile true
  have hm : D.A.eval (-D.a) = D.scale * (-D.a) * D.B.eval (-D.a) := D.profile false
  have hn : (-D.a)^2 = -1 := by rw [neg_sq, D.sq]
  rw [project_apply]
  simp only [symm, antisymm, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, hl D.sq 0 (by decide), hl D.sq 1 (by decide),
    hl hn 0 (by decide), hl hn 1 (by decide), ht D.sq, ht hn, jet_zero, hp, hm]
  funext i
  fin_cases i <;> simp
  ring

/-- The circle congruence gives equality of the five projected coordinates. -/
theorem project_eq (D : Source ℂ) (χ : Bool → ℂ) (hc : χ false ≠ 0)
    {P : ℂ[X]} {c : ℂ}
    (he : circle ℂ 3 ∣ P - (D.A + C c * (circle ℂ 2 * D.B))) :
    project D χ P = target (coordinates D χ hc) := by
  let Q := D.A + C c * (circle ℂ 2 * D.B)
  have hj (t : Bool) (k : ℕ) (hk : k < 3) :
      jet (point D.a t) k P = jet (point D.a t) k Q :=
    congrFun ((jets_eq D.sq 3 _ _).mpr he) (t,⟨k,hk⟩)
  have hp (k : ℕ) (hk : k < 3) : jet D.a k P = jet D.a k Q := hj true k hk
  have hm (k : ℕ) (hk : k < 3) : jet (-D.a) k P = jet (-D.a) k Q := hj false k hk
  have h : project D χ P = project D χ Q := by
    rw [project_apply,project_apply]
    simp only [symm, antisymm, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      hp 0 (by decide), hp 1 (by decide), hp 2 (by decide),
      hm 0 (by decide), hm 1 (by decide), hm 2 (by decide)]
  rw [h]
  unfold Q
  rw [C_mul', map_add, map_smul, project_last,
    smul_zero, add_zero, project_apply]
  rfl


end OddZeta.V3.Quotient.Obstruction.Cubic

#lint+ docBlameThm
