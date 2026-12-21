module

import Batteries.Tactic.Lint
public import OddZeta.V3.CharacterNaturality
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Descent through the suspension comparison · v3.0.0

After extension of scalars, a linear section of the ground field in
the larger field acts on coordinates of a given rational frame.
Every matrix over the ground field commutes with this additive
projection. We use the same projection in all cohomology groups. This
allows descent through the inverse of a selected comparison without
assuming it was already defined over the ground field.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character.Cube.Suspension

variable {K L E F : Type} [Field K] [Field L] [Algebra K L]
  [AddCommGroup E] [Module L E] [AddCommGroup F] [Module L F]

/-- A linear section for coefficient descent. -/
structure Retraction (K L : Type) [Field K] [Field L] [Algebra K L] where
  /-- Projection of the large coefficient field to the ground field. -/
  proj : L →ₗ[K] K
  /-- It fixes the ground field. -/
  fix : ∀ a, proj (algebraMap K L a) = a

/-- A section exists over every extension of fields. -/
def retraction (K L : Type) [Field K] [Field L] [Algebra K L] : Retraction K L :=
  let e := Algebra.linearMap K L
  let h := e.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
  ⟨h.choose, fun a => DFunLike.congr_fun h.choose_spec a⟩

/-- A ground-field form represented in an arbitrary finite basis. -/
structure Frame (K L E : Type) [Field K] [Field L] [Algebra K L]
    [AddCommGroup E] [Module L E] where
  /-- Coordinates of the ordinary realization. -/
  ι : Type
  /-- The group has finite dimension. -/
  [fin : Fintype ι]
  /-- The chosen rational basis after scalar extension. -/
  basis : Module.Basis ι L E

attribute [instance] Frame.fin

namespace Frame

variable (B : Frame K L E) (C : Frame K L F) (r : Retraction K L)

/-- The vector has coordinates in the ground field. -/
def Defined (x : E) := ∀ i, ∃ a, B.basis.repr x i = algebraMap K L a

/-- Each basis vector has coordinates over the ground field. -/
theorem basis_defined (i : B.ι) : B.Defined (B.basis i) := by
  classical
  intro j
  by_cases h : i = j
  · exact ⟨1, by rw [B.basis.repr_self_apply, ite_eq_left h, map_one]⟩
  · exact ⟨0, by rw [B.basis.repr_self_apply, ite_eq_right h, map_zero]⟩

/-- Coordinatewise application of the additive coefficient retraction. -/
def project : E →+ E where
  toFun x := B.basis.equivFun.symm fun i => algebraMap K L (r.proj (B.basis.repr x i))
  map_zero' := by simp
  map_add' := by
    intro x y
    apply B.basis.equivFun.injective
    rw [map_add B.basis.equivFun, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    funext i
    simp

/-- Calculation in one coordinate. -/
theorem coordinate (x : E) (i : B.ι) :
    B.basis.repr (B.project r x) i = algebraMap K L (r.proj (B.basis.repr x i)) :=
  congrFun (B.basis.equivFun.apply_symm_apply _) i

/-- Being fixed by the projection means precisely being defined over
the ground field. -/
theorem fixed (x : E) : B.project r x = x ↔ B.Defined x := by
  constructor
  · intro h i
    exact ⟨r.proj (B.basis.repr x i), by rw [← B.coordinate r x i, h]⟩
  · intro h
    apply B.basis.repr.injective
    ext i
    obtain ⟨a,ha⟩ := h i
    rw [B.coordinate, ha, r.fix]

/-- A single scalar multiple of a ground-field vector. -/
theorem scalar (a : L) {x : E} (h : B.Defined x) :
    B.project r (a • x) = algebraMap K L (r.proj a) • x := by
  apply B.basis.repr.injective
  ext i
  obtain ⟨b,hb⟩ := h i
  rw [B.coordinate, map_smul, Finsupp.smul_apply, smul_eq_mul, hb, mul_comm,
    ← Algebra.smul_def, map_smul, smul_eq_mul, map_mul, map_smul, Finsupp.smul_apply,
    smul_eq_mul, hb, mul_comm]

/-- Descent is natural for every ground-field matrix. -/
theorem natural (f : E →ₗ[L] F) (hf : ∀ x, B.Defined x → C.Defined (f x)) (x : E) :
    C.project r (f x) = f (B.project r x) := by
  rw [← B.basis.sum_repr x, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, C.scalar r _ (hf _ (B.basis_defined i)), B.scalar r _ (B.basis_defined i),
    map_smul]

end Frame

namespace Presentation

variable {z : ℂ} {n : ℕ} {T : Presentation z n L E}

/-- Ground-field models of the original comparison maps. No inverse on
the selected summands is included in the input. -/
structure Forms (K : Type) [Field K] [Algebra K L] (T : Presentation z n L E) where
  /-- Relative realization. -/
  rel : Frame K L T.rel.V
  /-- Absolute realization. -/
  abs : Frame K L T.abs.V
  /-- Open relative realization. -/
  tor : Frame K L T.tor.V
  /-- Realization of the original pair with the ordered top torus twist. -/
  base : Frame K L E
  /-- Pullbacks by resets are defined over the ground field. -/
  reset : ∀ i x, rel.Defined x → rel.Defined (T.rel.op.op i x)
  /-- The same holds for forgetting the boundary. -/
  forget : ∀ x, rel.Defined x → abs.Defined (T.forget.map x)
  /-- The same holds for restriction to the open part. -/
  restrict : ∀ x, rel.Defined x → tor.Defined (T.restrict.map x)
  /-- The ordered Künneth marking uses the same factor on the base side. -/
  top : ∀ x, tor.Defined x → base.Defined (T.top x)

namespace Forms

variable (D : Forms K T)

/-- The additive projection on each realization gives a common transport. -/
def transport (r : Retraction K L) : T.Transport T where
  rel := D.rel.project r
  abs := D.abs.project r
  tor := D.tor.project r
  base := D.base.project r
  reset i := D.rel.natural D.rel r _ (D.reset i)
  forget := D.rel.natural D.abs r _ D.forget
  restrict := D.rel.natural D.tor r _ D.restrict
  top x := (D.tor.natural D.base r _ D.top x).symm

/-- Inverting both selected arrows and including the result in absolute
cohomology preserves definition over the ground field. -/
theorem inclusion (x : E) (hx : D.base.Defined x) : D.abs.Defined (T.inclusion x) := by
  let r := retraction K L
  apply (D.abs.fixed r _).mp
  exact ((D.transport r).inclusion x).trans (congrArg T.inclusion ((D.base.fixed r x).mpr hx))

end Forms

end Presentation

end OddZeta.V3.Character.Cube.Suspension

#lint+ docBlameThm
