module

import Batteries.Tactic.Lint
public import OddZeta.V3.LevelMotionSingle
public import OddZeta.V3.GeneralMotionFreedom
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.LinearAlgebra.BilinearMap

/-! # Joint span of the rotated central brackets · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.LevelMotion

open scoped Classical

variable {K I : Type} [Field K] {q : I → ℕ} {J : I → Type} [∀ i, LinearOrder (J i)]

/-- All cross terms at once, assembled as a bilinear map. -/
def cross (P : ∀ i, Polarization K (q i)) :
    First K q J →ₗ[K] First K q J →ₗ[K] Centre K q J :=
  LinearMap.mk₂ K (fun x y i => (P i).cross (x i) (y i))
    (by intro x x' y; funext i b; simp [Polarization.cross])
    (by intro a x y; funext i b; simp [Polarization.cross])
    (by intro x y y'; funext i b; simp [Polarization.cross])
    (by intro a x y; funext i b; simp [Polarization.cross])

/-- The commutator entry in the joint centre is the one-level shift. -/
theorem cross_sub (P : ∀ i, Polarization K (q i)) (x y : First K q J)
    (i : I) (b : Pole (q i) (J i)) :
    (cross P x y - cross P y x) i b = (P i).shift (x i) (y i) b := rfl

/-- Any subspace containing the brackets contains the full retained centre. -/
theorem brackets_full [CharZero K] [Fintype I] [∀ i, Fintype (J i)]
    (P : ∀ i, Polarization K (q i)) (hq : ∀ i, 3 ≤ q i) :
    GeneralMotion.FullBracket (cross (J := J) P) := by
  intro W h
  apply top_unique
  intro u _
  rw [← Finset.univ_sum_single u]
  apply W.sum_mem
  intro i _
  have he : (Pi.single i (u i) : Centre K q J) = ∑ b : Pole (q i) (J i),
      (Pi.single i (Pi.single b (u i b)) : Centre K q J) := by
    let f : (Pole (q i) (J i) → K) →ₗ[K] Centre K q J :=
      LinearMap.single K (fun k => Pole (q k) (J k) → K) i
    change f (u i) = ∑ b, f (Pi.single b (u i b))
    rw [← map_sum, Finset.univ_sum_single]
  rw [he]
  apply W.sum_mem
  intro b _
  obtain ⟨x,y,hxy⟩ := (P i).single (hq i) b (u i b)
  let X : First K q J := Pi.single i x
  let Y : First K q J := Pi.single i y
  have hf : Pi.single i (Pi.single b (u i b)) = cross P X Y - cross P Y X := by
    funext k a
    rw [cross_sub]
    by_cases hk : k = i
    · subst k
      simp only [Pi.single_eq_same, X, Y, hxy]
      by_cases ha : a = b
      · subst a; simp
      · simp [ha]
    · simp [X, Y, Pi.single_eq_of_ne hk, Polarization.shift, Polarization.cross]
  rw [hf]
  exact h X Y

end OddZeta.V3.LevelMotion

#lint+ docBlameThm
