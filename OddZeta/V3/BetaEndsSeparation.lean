module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaEndsSigns
public import OddZeta.V3.BetaEndsActual
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEndsSeparation · v3.0.0

Single-sign separation on rationalized modules over endomorphism
fields. All signs are produced over the rotation field, independently
of the number field used to mark the endpoints.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Ends

variable {p q l d : ℕ} {A : Type*}


open Finset

variable {Q D : A → ℕ} {K L E U W : Type*}
    [Field K] [Field L] [Algebra K L] [Field E]
    [AddCommGroup U] [Module E U] [AddCommGroup W] [Module E W]

/-- Equivariance only for the images of the specified points. The
comparison of rationalized modules may take place over a larger field
without forcing the sign automorphisms to fix the marking field. -/
structure Equivariance (K : Type*) [Field K] [Algebra K L]
    (E : Type*) [Field E] [Module E U] [Module E W] (v : A → L) (u : A → U) where
  /-- Passage to geometric points modulo torsion. -/
  lift : U →ₗ[E] W
  /-- Absolute automorphisms over the cyclotomic field act linearly. -/
  act : (L ≃ₐ[K] L) → W →ₗ[E] W
  /-- Invariance when the ordinate is unchanged. -/
  fixed : ∀ (σ : L ≃ₐ[K] L) i, σ (v i) = v i → act σ (lift (u i)) = lift (u i)
  /-- The hyperelliptic involution acts by minus one. -/
  flipped : ∀ (σ : L ≃ₐ[K] L) i, σ (v i) = -v i → act σ (lift (u i)) = -lift (u i)

/-- Independent signs imply linear independence over the endomorphism
field as soon as all the images are nonzero. -/
theorem separate [Fintype A] {v : A → L} {u : A → U}
    (T : Equivariance (W := W) K E v u) (h2 : (2:E) ≠ 0)
    (hn : ∀ i, T.lift (u i) ≠ 0)
    (hs : ∀ j, ∃ σ : L ≃ₐ[K] L, σ (v j) = -v j ∧ ∀ i, i ≠ j → σ (v i) = v i) :
    LinearIndependent E u := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  obtain ⟨σ,hσ,hfix⟩ := hs j
  have he : (∑ i, c i • T.lift (u i)) = 0 := by
    simpa only [map_sum,map_smul,map_zero] using congrArg T.lift hc
  have hf : (∑ i, c i • T.act σ (T.lift (u i))) = 0 := by
    simpa only [map_sum,map_smul,map_zero] using congrArg (T.act σ) he
  have hd := congrArg₂ (·-·) he hf
  rw [← sum_sub_distrib,sum_eq_single j,sub_zero] at hd
  · rw [T.flipped σ j hσ,smul_neg,sub_neg_eq_add,← two_smul E] at hd
    exact (smul_eq_zero.mp ((smul_eq_zero.mp hd).resolve_left h2)).resolve_right (hn j)
  · intro i _ hi
    rw [T.fixed σ i (hfix i hi),sub_self]
  simp

/-- Isolating signs for the actual real endpoints viewed geometrically. -/
theorem Spaced.actual_signs (K : Type*) [Field K] [NumberField K] [Algebra K Numbers]
    [NeZero d] [IsCyclotomicExtension {d} ℚ K] [Fintype A]
    (H : Spaced Q D) (hd : ∀ i, d ∣ Q i) (j : A) :
    ∃ σ : Numbers ≃ₐ[K] Numbers, σ (H.ordinate j) = -H.ordinate j ∧
      ∀ i, i ≠ j → σ (H.ordinate i) = H.ordinate i := by
  let : IsGalois ℚ Numbers := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  let : IsGalois K Numbers := IsGalois.tower_top_of_isGalois ℚ K Numbers
  exact H.isolate hd (fun i => by rw [H.ordinate_sq,map_rad]) H.ordinate_ne j

/-- Sign separation across all levels above d. -/
theorem Spaced.independent [NumberField K] [Algebra K Numbers]
    [NeZero d] [IsCyclotomicExtension {d} ℚ K] [Fintype A]
    (H : Spaced Q D) (hd : ∀ i, d ∣ Q i) {u : A → U}
    (T : Equivariance (W := W) K E H.ordinate u) (h2 : (2:E) ≠ 0)
    (hn : ∀ i, T.lift (u i) ≠ 0) : LinearIndependent E u :=
  separate T h2 hn (H.actual_signs K hd)


end OddZeta.V3.Beta.Ends

#lint+ docBlameThm
