module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEulerRelations
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEulerReduction · v3.0.0

Unified reduction for the polynomial and the linear statements.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion

open Beta Beta.Euler Finset

variable {n : ℕ} {D : Type} [LinearOrder D]
variable {R W : Type*} [Field R] [CharZero R] [AddCommGroup W] [Module R W]


open MvPolynomial

variable {ι : Type} {q : ι → ℕ} {J : ι → Type} [∀ i, LinearOrder (J i)]
    {t : ∀ i, J i → ℝ} {B : IntermediateField ℚ ℂ}

variable {A : Type*} [CommRing A] [Algebra B A]

variable {H : Ground B q t} {x : Sheet q J → A} {M : Submodule B A}

/-- The compact coordinates are either retained or given by the
elementary inverse sine. -/
theorem recover_first (hC : ∀ c : B, algebraMap B A c ∈ M)
    (hr : ∀ a, x (retain q J a) ∈ M) (he : ∀ p, Relation H x p → p ∈ M)
    (i : ι) (j : J i) (a : Slot (q i)) : firstAt x i j a ∈ M := by
  by_cases ha : 2*index a = q i
  · simpa only [sub_add_cancel] using M.add_mem (he _ (.middle i j a ha))
      (hC (H.middle i j a ha))
  exact hr (.inl ⟨i,j,⟨a,ha⟩⟩)

omit [∀ i, LinearOrder (J i)] in
/-- Only products of nonmiddle compact entries enter the correction. -/
theorem correction_mem (hC : ∀ c : B, algebraMap B A c ∈ M)
    (hp : ∀ i j l a, 2*index a ≠ q i →
      firstAt x i j (opposite a) * firstAt x i l a ∈ M)
    (i : ι) (j l : J i) (k : Slot (q i)) : correctionAt H x i j l k ∈ M := by
  apply M.add_mem (hC _)
  apply M.sum_mem
  intro a _
  by_cases ha : 2*index a = q i
  · have hc : Ground.coefficient H.roots k a = 0 := Subtype.ext (weight_middle k a ha)
    rw [hc,map_zero,zero_mul]
    exact M.zero_mem
  rw [← Algebra.smul_def]
  exact M.smul_mem _ (hp i j l a ha)

/-- The full array belongs to every space containing constants, the
retained coordinates, the indicated quadratic products and the values
of all displayed relations. -/
theorem recover_sheet (hC : ∀ c : B, algebraMap B A c ∈ M)
    (hr : ∀ a, x (retain q J a) ∈ M) (he : ∀ p, Relation H x p → p ∈ M)
    (hp : ∀ i j l a, 2*index a ≠ q i →
      firstAt x i j (opposite a) * firstAt x i l a ∈ M)
    (u : Sheet q J) : x u ∈ M := by
  rcases u with ⟨i,j,a⟩|⟨i,j,l,k⟩
  · exact recover_first hC hr he i j a
  apply recover_poles (M := M) (f := poleAt x i) (H.level i) _ _ _ j l k
  · intro j l k
    simpa only [sub_add_cancel] using
      M.add_mem (he _ (.reversal i j l k)) (correction_mem (H := H) hC hp i j l k)
  · exact fun j l k hk => hr (.inr ⟨i,⟨(j,l,k),hk⟩⟩)
  intro h j l
  simpa only [sub_add_cancel] using
    M.add_mem (he _ (.oddSum i j l h)) (hC (H.oddSum i j l h))

/-- The same elimination in a subalgebra needs no separate assumption
on quadratic products. -/
theorem recover_algebra {S : Subalgebra B A}
    (hr : ∀ a, x (retain q J a) ∈ S) (he : ∀ p, Relation H x p → p ∈ S)
    (u : Sheet q J) : x u ∈ S := by
  have hf := recover_first (M := S.toSubmodule) S.algebraMap_mem hr he
  exact recover_sheet (M := S.toSubmodule) S.algebraMap_mem hr he
    (fun _ _ _ _ _ => S.mul_mem (hf _ _ _) (hf _ _ _)) u


end OddZeta.V3.LevelMotion

#lint+ docBlameThm
