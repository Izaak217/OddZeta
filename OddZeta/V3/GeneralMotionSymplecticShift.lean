module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticSubstitution
public import OddZeta.V3.GeneralMotionSymplecticFrame
import Mathlib.Tactic.Ring

/-! # Compact translations on the original columns · v3.0.0

Right translation of every marked entry is a linear combination of
the entries. On any locus with multiplicative multiplier this gives
an explicit transformation of the padded columns.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open scoped Classical
open Period (Powers moments)

variable {K U : Type} [Field K] [Fintype U] {N : ℕ}

variable {D V : Type} [Fintype D] [AddCommGroup V] [Module K V]
    {degree : D → ℕ} (W : Words K V degree)

namespace Words

/-- Each translated padded column lies in the span of the original columns. -/
def Shift (Ω : Set (End K V)) (g : End K V) : Prop :=
  ∀ d, ∃ z : D → K, ∀ m ∈ Ω, W.value m z = W.padded d (m * g)

/-- A single word is read on the corresponding coordinate vector. -/
theorem value_single [DecidableEq D] (m : End K V) (d : D) :
    W.value m (Pi.single d 1) = W.padded d m := by
  rw [value_apply]
  simp [Pi.single_apply]

/-- The marked linear coordinates and the multiplier give the full
translation formula for every bounded product of entries. -/
theorem monomials_shift (N : ℕ) (entry : U → End K V →ₗ[K] K)
    (mu : End K V → K) (reg : GeneralMotion.Regular mu)
    (scale : ∀ (a : K) m, mu (a • m) = a^2 * mu m)
    {Ω : Set (End K V)} {g : End K V}
    (c : U → U → K) (η : K)
    (he : ∀ m ∈ Ω, ∀ i, entry i (m * g) = ∑ j, c i j * entry j m)
    (hm : ∀ m ∈ Ω, mu (m * g) = mu m * η) :
    (Words.monomials N entry mu reg scale).Shift Ω g := by
  intro d
  let p := pad (wordDegree (U := U) (N := N)) d
  refine ⟨∑ f : Letters d → U, (η ^ p * ∏ a, c a.1 (f a)) •
    Pi.single (substitute d f) 1,?_⟩
  intro m h
  rw [map_sum]
  simp only [map_smul,smul_eq_mul,Words.value_single]
  have hentry : (fun i => entry i (m * g)) = (fun i => ∑ j, c i j * entry j m) :=
    funext (he m h)
  simp only [padded,monomials,hentry,hm m h,substitute_sum d c (fun j => entry j m),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [p,pad,substitute_degree,mul_pow]
  ring

end Words
end OddZeta.V3.Symplectic

#lint+ docBlameThm
