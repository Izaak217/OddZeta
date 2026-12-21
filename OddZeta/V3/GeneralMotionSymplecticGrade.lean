module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticFlag

/-! # Exact graded representations supply the old flag tests · v3.0.0

A quotient action enters only on actual arithmetic elements. Its
linear lifting is constructed internally and need not be equivariant.
Commutation avoids any assumption that the pure blocks split.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open Compact (Tangent Joint Perfect)
open GeneralMotion (Regular PolynomialMap)

variable {K A G : Type} [Field K] [Ring A] [Algebra K A] [Group G]
    {σ : G →* A}

variable {g : ℕ} {ι W : Type} [AddCommGroup W] [Module K W]
    {R : ι → Smaller K σ g} {Q : A →ₐ[K] End K W}

variable {X : Type} [AddCommGroup X] [Module K X]
    {U U' : Submodule K W} {r : G →* End K X}

/-- A realization of the arithmetic action on one quotient of the
old filtration. Only the restriction of the coordinate map to U matters. -/
structure Grade (σ : G →* A) (Q : A →ₐ[K] End K W)
    (U U' : Submodule K W) (r : G →* End K X) where
  /-- Coordinates on the quotient. -/
  read : W →ₗ[K] X
  /-- Surjectivity on the chosen step. -/
  onto : ∀ x : X, ∃ y ∈ U, read y = x
  /-- The kernel on the chosen step. -/
  kernel : ∀ x ∈ U, read x = 0 ↔ x ∈ U'
  /-- The chosen step is stable under the arithmetic action. -/
  stable : ∀ s : G, ∀ x ∈ U, Q (σ s) x ∈ U
  /-- Equivariance of quotient coordinates on the original elements. -/
  action : ∀ s : G, ∀ x ∈ U, read (Q (σ s) x) = r s (read x)

namespace Grade

variable (D : Grade σ Q U U' r)

include D in
/-- Commuting actions on a quotient form an abelian step. -/
theorem abelian (h : ∀ s t, Commute (r s) (r t)) : AbelianStep σ Q U U' := by
  intro s t x hx
  rw [map_sub,map_mul,map_mul,LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp]
  apply (D.kernel _ (U.sub_mem (D.stable s _ (D.stable t _ hx))
    (D.stable t _ (D.stable s _ hx)))).mp
  rw [map_sub,D.action s _ (D.stable _ _ hx),D.action t _ (D.stable _ _ hx),
    D.action s _ hx,D.action t _ hx]
  exact sub_eq_zero.mpr (DFunLike.congr_fun (h s t).eq _)

/-- A quotient admits linear lifts into the correct filtration space. -/
theorem lift : ∃ L : X →ₗ[K] W, (∀ x, L x ∈ U) ∧ ∀ x, D.read (L x) = x := by
  let q := D.read.comp U.subtype
  have h : Function.Surjective q := by
    intro x
    obtain ⟨y,hy,he⟩ := D.onto x
    exact ⟨⟨y,hy⟩,he⟩
  obtain ⟨s,hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  exact ⟨U.subtype.comp s,fun x => (s x).property,fun x => DFunLike.congr_fun hs x⟩

include D in
/-- Any linear readout of compact actions on the quotient gives a
compact step, without an arithmetic splitting. -/
theorem compact (L : (∀ i, End K (R i).W) →ₗ[K] End K X)
    (h : ∀ s, L (fun i => (R i).action s) = r s) : CompactStep R Q U U' := by
  obtain ⟨q,hq,hr⟩ := D.lift
  let M : (∀ i, End K (R i).W) →ₗ[K] End K W :=
    { toFun := fun z => q.comp ((L z).comp D.read)
      map_add' := fun a b => by ext; simp
      map_smul' := fun c a => by ext; simp }
  refine ⟨M,fun s x hx => ?_⟩
  change Q (σ s) x - q (L (fun i => (R i).action s) (D.read x)) ∈ U'
  rw [h,← D.kernel _ (U.sub_mem (D.stable s x hx) (hq _)),map_sub,
    D.action s x hx,hr,sub_self]

/-- The actual compact representation itself is an admissible grade. -/
theorem single (i : ι) (E : Grade σ Q U U' (R i).action) : CompactStep R Q U U' :=
  E.compact (R := R) (LinearMap.proj i) (fun _ => rfl)

end Grade
end OddZeta.V3.Symplectic

#lint+ docBlameThm
