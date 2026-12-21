module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticCast

/-! # Reconstruction on the comparison locus · v3.0.0

The scalar multiples of the marked rational points are dense on
the requested comparison locus. Passing first through the signed
rational pair suffices even if both parities occur.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Symplectic

open Module
open GeneralMotion (Regular)
open scoped Classical

variable {D V₀ C : Type} [Fintype D] [AddCommGroup V₀] [Module ℚ V₀]
    {degree : D → ℕ}

variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (W : Words K V degree)

/-- Transfer data from rational compact points to a locus of comparison matrices. -/
structure Spread (R : Words ℚ V₀ degree) (S₀ : Set (End ℚ V₀))
    (W : Words K V degree) (Ω : Set (End K V)) where
  /-- Negation belongs to the compact action. -/
  negative : ∀ s ∈ S₀, -s ∈ S₀
  /-- Marking of the rational compact points. -/
  mark : S₀ → End K V
  /-- The given matrix words are defined over the rational marking. -/
  agrees : ∀ s : S₀, ∀ d, W.padded d (mark s) = (R.padded d s.val : K)
  /-- Compact rational points and common scalar homotheties suffice
  to test each polynomial identity on the comparison locus. -/
  dense : ∀ f : End K V → K, Regular f → (∀ s : S₀, ∀ a : K, f (a • mark s) = 0) →
    ∀ m ∈ Ω, f m = 0

/-- Evaluation of a rational column in an extended realization. -/
def Words.rationalValue (m : End K V) : (D → ℚ) →ₗ[ℚ] K where
  toFun z := W.value m (fun d => (z d : K))
  map_add' z y := by
    simp only [W.value_apply,Pi.add_apply,Rat.cast_add,mul_add,Finset.sum_add_distrib]
  map_smul' a z := by
    simp only [W.value_apply,Pi.smul_apply,smul_eq_mul,Rat.cast_mul,RingHom.id_apply,
      Rat.smul_def,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

/-- The raw padded word is the image of its coordinate vector. -/
theorem Words.rationalValue_single (m : End K V) (d : D) :
    W.rationalValue m (Pi.single d 1) = W.padded d m := by
  change W.value m _ = _
  rw [W.value_apply]
  simp [Pi.single_apply,apply_ite]

variable {R : Words ℚ V₀ degree} {S₀ : Set (End ℚ V₀)}
    {W : Words K V degree} {Ω : Set (End K V)} (P : Spread R S₀ W Ω)

/-- A relation detected over the rational points survives comparison,
including on a nontrivial multiplier fibre. -/
theorem Spread.vanish (P : Spread R S₀ W Ω) (z : D → ℚ)
    (hz : z ∈ R.relations S₀) (m : End K V) (hm : m ∈ Ω) :
    W.rationalValue m z = 0 := by
  have he := (R.mem_relations S₀ z).mp hz
  apply P.dense _ (W.value_regular (fun d => (z d : K))) _ m hm
  intro s a
  apply W.scale_zero
  · rw [W.cast_value R s.val _ (P.agrees s),he _ s.property,Rat.cast_zero]
  · have hr (d : D) : W.padded d (-P.mark s) = (R.padded d (-s.val) : K) := by
      rw [W.padded_neg,R.padded_neg,P.agrees]
      rcases show degree d % 2 = 0 ∨ degree d % 2 = 1 by omega with h|h <;> simp [h]
    rw [W.cast_value R (-s.val) _ hr,he _ (P.negative _ s.property),Rat.cast_zero]

/-- On the comparison locus the reduced row reconstructs each padded word. -/
theorem Frame.reconstruct [Fintype C] (E : Frame R S₀ C) (P : Spread R S₀ W Ω)
    (m : End K V) (hm : m ∈ Ω) (d : D) :
    (∑ i, (E.project d i : K) * E.reduced W m i) = W.padded d m := by
  have h := P.vanish _ (E.relation d) m hm
  rw [map_sub,W.rationalValue_single,sub_eq_zero,map_sum] at h
  simp only [map_smul,Rat.smul_def] at h
  exact h.symm
end OddZeta.V3.Symplectic

#lint+ docBlameThm
