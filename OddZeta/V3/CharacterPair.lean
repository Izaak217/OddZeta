module

import Batteries.Tactic.Lint
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-! # Coordinates of the marked torus and the open complement · v3.0.0

These are identities over arbitrary coefficient fields. The forward and
inverse coordinates are regular on the indicated charts, with each
denominator proved nonzero. No cohomological excision or comparison
principle is inferred from a bijection of sets.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube.Pair

open Finset

variable {K : Type} [Field K] {d n r : ℕ} {z c : K}

/-- Equation of the removed divisor. -/
def normal (z : K) (t : Fin n → K) : K := 1 - z * ∏ i, t i

/-- The part where no coordinate vanishes. -/
abbrev Torus (K : Type) [Field K] (n : ℕ) := {t : Fin n → K // ∏ i, t i ≠ 0}

/-- The equation with an arbitrary prescribed nonzero right hand side. -/
abbrev Slice (z c : K) (d : ℕ) := {t : Fin (d+1) → K // z * ∏ i, t i = c}

/-- The removed divisor in dimension d+1. -/
abbrev Divisor (z : K) (d : ℕ) := Slice z 1 d

/-- Punctures used in the normal coordinate. -/
abbrev Punctured (K : Type) [Field K] := {u : K // u ≠ 0 ∧ u ≠ 1}

/-- The torus inside the open complement. -/
abbrev Chart (z : K) (d : ℕ) :=
  {t : Fin (d+1) → K // normal z t ≠ 0 ∧ ∏ i, t i ≠ 0}

/-- Decomposition of the marked product with its last factor singled out. -/
theorem split (z : K) (t : Fin (d+1) → K) :
    z * ∏ i, t i = (z * ∏ i, Fin.init t i) * t (Fin.last d) := by
  rw [Fin.prod_univ_castSucc, mul_assoc]
  rfl

/-- Reattaching the last coordinate gives the prescribed product. -/
theorem snoc (z : K) (u : Fin d → K) (v : K) :
    z * ∏ i, (Fin.snoc u v : Fin (d+1) → K) i = (z * ∏ i, u i) * v := by
  rw [split, Fin.init_snoc, Fin.snoc_last]

/-- The initial coordinates have nonzero product at a torus point. -/
theorem init_ne {t : Fin (d+1) → K} (h : ∏ i, t i ≠ 0) :
    ∏ i, Fin.init t i ≠ 0 := by
  rw [Fin.prod_univ_castSucc] at h
  exact left_ne_zero_of_mul h

/-- Nonzero product excludes every zero face. -/
theorem coord_ne {t : Fin n → K} (h : ∏ i, t i ≠ 0) (i : Fin n) : t i ≠ 0 :=
  (prod_ne_zero_iff.mp h) i (mem_univ i)

/-- Every coordinate on the removed divisor is invertible. -/
theorem divisor_ne (t : Divisor z d) (i : Fin (d+1)) : t.val i ≠ 0 :=
  coord_ne (right_ne_zero_of_mul (t.property.trans_ne one_ne_zero)) i

/-- The removed divisor cannot meet all the faces at one. -/
theorem free_coordinate (hz : z ≠ 1) (t : Divisor z d) :
    ∃ i : Fin (d+1), t.val i ≠ 1 := by
  by_contra! h
  apply hz
  simpa only [h, prod_const_one, mul_one] using t.property

/-- Solving for the last coordinate on a nonzero fiber. -/
def solve (z c : K) (u : Torus K d) : Fin (d+1) → K :=
  Fin.snoc u.val (c / (z * ∏ i, u.val i))

/-- The only denominator in the formula is a unit. -/
theorem solve_den (hz : z ≠ 0) (u : Torus K d) : z * ∏ i, u.val i ≠ 0 :=
  mul_ne_zero hz u.property

/-- Substitution gives the required equation. -/
theorem solve_eq (hz : z ≠ 0) (c : K) (u : Torus K d) :
    z * ∏ i, solve z c u i = c := by
  rw [solve, snoc, mul_div_cancel₀ _ (solve_den hz u)]

/-- The first d coordinates remain unchanged. -/
theorem solve_init (z c : K) (u : Torus K d) : Fin.init (solve z c u) = u.val :=
  Fin.init_snoc _ _

/-- Recovering a point from its marked product. -/
theorem solve_recover (hz : z ≠ 0) (t : Fin (d+1) → K) (h : ∏ i, t i ≠ 0) :
    solve z (z * ∏ i, t i) ⟨Fin.init t, init_ne h⟩ = t := by
  rw [solve, split]
  simp only [mul_div_cancel_left₀ _ (mul_ne_zero hz (init_ne h)), Fin.snoc_init_self]

/-- Omitting the last face identifies each nonzero fiber with a torus. -/
def sliceEquiv (hz : z ≠ 0) (hc : c ≠ 0) (d : ℕ) : Slice z c d ≃ Torus K d where
  toFun t := ⟨Fin.init t.val, init_ne (right_ne_zero_of_mul (t.property.trans_ne hc))⟩
  invFun u := ⟨solve z c u, solve_eq hz c u⟩
  left_inv t := by
    apply Subtype.ext
    have hp := right_ne_zero_of_mul (t.property.trans_ne hc)
    let u : Torus K d := ⟨Fin.init t.val, init_ne hp⟩
    exact (congrArg (fun b => solve z b u) t.property.symm).trans (solve_recover hz t.val hp)
  right_inv u := Subtype.ext (solve_init z c u)

/-- The remaining marked one faces are precisely the coordinate faces
of the product of relative tori. -/
theorem slice_face (hz : z ≠ 0) (t : Divisor z d) (i : Fin d) :
    (sliceEquiv hz one_ne_zero d t).val i = 1 ↔ t.val i.castSucc = 1 := Iff.rfl

/-- The distinguished last face is the same divisor one dimension below. -/
def faceEquiv (z : K) (d : ℕ) :
    {t : Divisor z (d+1) // t.val (Fin.last (d+1)) = 1} ≃ Divisor z d where
  toFun t := ⟨Fin.init t.val.val, by
    have h := t.val.property
    rw [split, t.property, mul_one] at h
    exact h⟩
  invFun t := ⟨⟨(Fin.snoc t.val 1 : Fin (d+2) → K), by rw [snoc, t.property, mul_one]⟩,
    Fin.snoc_last (α := fun _ : Fin (d+2) => K) (1 : K) t.val⟩
  left_inv t := by
    apply Subtype.ext
    apply Subtype.ext
    change (Fin.snoc (Fin.init t.val.val) 1 : Fin (d+2) → K) = t.val.val
    exact (congrArg (fun b : K => (Fin.snoc (Fin.init t.val.val) b : Fin (d+2) → K))
      t.property.symm).trans (Fin.snoc_init_self _)
  right_inv t := Subtype.ext (Fin.init_snoc (α := fun _ : Fin (d+2) => K) (1 : K) t.val)

/-- The open complement in torus coordinates has the declared punctures. -/
theorem punctured (hz : z ≠ 0) (t : Chart z d) :
    normal z t.val ≠ 0 ∧ normal z t.val ≠ 1 := by
  refine ⟨t.property.1, ?_⟩
  rw [normal, Ne, sub_eq_self]
  exact mul_ne_zero hz t.property.2

/-- Product chart for the map used to mark the normal residue. -/
def openEquiv (hz : z ≠ 0) (d : ℕ) : Chart z d ≃ Punctured K × Torus K d where
  toFun t := (⟨normal z t.val, punctured hz t⟩, ⟨Fin.init t.val, init_ne t.property.2⟩)
  invFun u := ⟨solve z (1-u.1.val) u.2, by
    have h := solve_eq hz (1-u.1.val) u.2
    exact ⟨by rw [normal, h, sub_sub_cancel]; exact u.1.property.1,
      right_ne_zero_of_mul (h.trans_ne (sub_ne_zero.mpr u.1.property.2.symm))⟩⟩
  left_inv t := by
    apply Subtype.ext
    let v : Torus K d := ⟨Fin.init t.val, init_ne t.property.2⟩
    have he : 1 - normal z t.val = z * ∏ i, t.val i := sub_sub_cancel _ _
    exact (congrArg (fun b => solve z b v) he).trans (solve_recover hz t.val t.property.2)
  right_inv u := by
    apply Prod.ext
    · apply Subtype.ext
      change normal z (solve z (1-u.1.val) u.2) = u.1.val
      rw [normal, solve_eq hz, sub_sub_cancel]
    · exact Subtype.ext (solve_init z (1-u.1.val) u.2)

end OddZeta.V3.Character.Cube.Pair

#lint+ docBlameThm
