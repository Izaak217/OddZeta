module

import Batteries.Tactic.Lint
public import OddZeta.V3.CompactJoint

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Order
import Mathlib.Tactic.SplitIfs

/-! # Coordinates detecting symplectic directions · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Compact

open Module Symplectic
variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
variable {I : Type} [LinearOrder I]

/-- A basis and its dual for the symplectic form. -/
structure Frame (P : Form K V) (I : Type) [LinearOrder I] where
  /-- Basis vectors. -/
  e : I → V
  /-- Vectors dual to this basis. -/
  u : I → V
  /-- Evaluation of the pairing. -/
  dual : ∀ i j, P.ψ (e i) (u j) = if i = j then 1 else 0

namespace Frame
variable {P : Form K V} (F : Frame P I)

/-- Evaluate the symmetric bilinear matrix above the diagonal. -/
def read (i : Pole I) : End K V →ₗ[K] K where
  toFun A := P.ψ (A (F.u i.val.1)) (F.u i.val.2)
  map_add' A B := by rw [LinearMap.add_apply,map_add,LinearMap.add_apply]
  map_smul' a A := by
    simp only [LinearMap.smul_apply,map_smul,RingHom.id_apply]

/-- Polarized tangents on the entries of a symmetric matrix. -/
def direction (i : Pole I) : End K V :=
  T P (F.e i.val.1 + F.e i.val.2) - T P (F.e i.val.1) - T P (F.e i.val.2)

omit [CharZero K] in
/-- Two elementary terms on each symmetric entry. -/
theorem entry (i j : Pole I) :
    F.read i (F.direction j) =
    (if j.val.1 = i.val.1 then 1 else 0) * (if j.val.2 = i.val.2 then 1 else 0) +
    (if j.val.2 = i.val.1 then 1 else 0) * (if j.val.1 = i.val.2 then 1 else 0) := by
  change P.ψ (F.direction j (F.u i.val.1)) (F.u i.val.2) = _
  simp only [direction,LinearMap.sub_apply,T_apply,map_add,LinearMap.add_apply,F.dual,
    map_sub,map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

/-- Neither a diagonal nor an off-diagonal direction vanishes. -/
theorem diagonal (i : Pole I) : F.read i (F.direction i) ≠ 0 := by
  rw [entry]
  by_cases h : i.val.1 = i.val.2
  · norm_num [h]
  · norm_num [h,Ne.symm h]

omit [CharZero K] in
/-- Distinct unordered pairs are separated by the chosen evaluations. -/
theorem off {i j : Pole I} (hn : j ≠ i) : F.read i (F.direction j) = 0 := by
  rw [entry]
  have hi := i.property
  have hj := j.property
  split_ifs <;> first | ring1 | exfalso; apply hn; apply Subtype.ext; apply Prod.ext <;> order

end Frame

variable {L : Type} [AddCommGroup L] [Module K L]
namespace Joint

variable {P : Form K V} {D : Joint P L} {S U : Submodule K L}

/-- A solvable step in the old system cannot remove any compact tangent. -/
theorem derived (h : D.Total S) (hs : D.Stable S) (hu : D.Stable U)
    (nd : Perfect P) (kill : ∀ x ∈ S, ∀ y ∈ S, D.bracket x y ∈ U) :
    D.Total U := by
  obtain ⟨x,y,hxy⟩ := P.nonzero
  obtain ⟨a,ha,he⟩ := h x
  obtain ⟨b,hb,hf⟩ := h y
  refine lift hu nd (kill b hb _ (hs b a ha)) ?_
  rw [D.preserves,D.preserves,he,hf,double]
  have hy : y ≠ 0 := by intro e; simp [e] at hxy
  exact smul_ne_zero (mul_ne_zero (by norm_num) (across hxy)) (t_ne nd hy)

end Joint

end OddZeta.V3.Compact

#lint+ docBlameThm
