module

import Batteries.Tactic.Lint
public import OddZeta.V3.GeneralMotionSymplecticFrame

/-! # Transport of compact rows from rational points · v3.0.0

Each rational symplectic matrix is required to have a matching
point in the arithmetic compact group. A rational spanning test
then works with arbitrary coefficients of the arithmetic field.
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

/-- Matching of the rational word values on the chosen comparison points. -/
def Contains (R : Words ℚ V₀ degree) (S₀ : Set (End ℚ V₀))
    (W : Words K V degree) (S : Set (End K V)) : Prop :=
  ∀ s ∈ S₀, ∃ t ∈ S, ∀ d, W.padded d t = (R.padded d s : K)

namespace Words

variable (R : Words ℚ V₀ degree)

/-- Matching the marked words before and after padding is enough to transport
every rational functional identity. -/
theorem cast_value (s : End ℚ V₀) (t : End K V)
    (h : ∀ d, W.padded d t = (R.padded d s : K)) (z : D → ℚ) :
    W.value t (fun d => (z d : K)) = (R.value s z : K) := by
  simp only [W.value_apply,R.value_apply,h,Rat.cast_sum,Rat.cast_mul]

end Words

/-- Rational points spanning a coordinate space still separate
linear tests with coefficients in any characteristic zero field. -/
theorem cast_total {X : Type} [Fintype C] (u : X → C → ℚ)
    (hu : Submodule.span ℚ (Set.range u) = ⊤) (c : C → K)
    (hc : ∀ x, (∑ i, c i * (u x i : K)) = 0) (j : C) : c j = 0 := by
  have h (y : C → ℚ) : (∑ i, c i * (y i : K)) = 0 := by
    have hy : y ∈ Submodule.span ℚ (Set.range u) := by rw [hu]; exact Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y he =>
      obtain ⟨x,rfl⟩ := he
      exact hc x
    | zero => simp
    | add _ _ _ _ ih ik =>
      simp only [Pi.add_apply,Rat.cast_add,mul_add,Finset.sum_add_distrib,ih,ik,add_zero]
    | smul a x _ ih =>
      simp only [Pi.smul_apply,smul_eq_mul,Rat.cast_mul]
      simp_rw [mul_left_comm (c _) (a : K),← Finset.mul_sum,ih,mul_zero]
  simpa [Pi.single_apply,apply_ite] using h (Pi.single j 1)

namespace Frame

variable {R : Words ℚ V₀ degree} {S₀ : Set (End ℚ V₀)} (E : Frame R S₀ C)

/-- Scalar multiples of the arithmetic symplectic matrices span on
every common nonzero scale. The two parities may occur together. -/
theorem scaled_total [Fintype C] {S : Set (End K V)} (inc : Contains R S₀ W S)
    (neg : ∀ m ∈ S, -m ∈ S) {a : K} (ha : a ≠ 0) :
    Submodule.span K (Set.range fun s : S => E.reduced W (a • s.val)) = ⊤ := by
  rw [Period.total_iff]
  intro c hc j
  let z := ∑ i, c i • fun d => (E.lift i d : K)
  have hz : z ∈ W.relations S := W.relations_scaled S neg z ha (by
    intro m hm
    dsimp only [z]
    rw [← E.test]
    exact hc ⟨m,hm⟩)
  apply cast_total _ E.total c _ j
  intro s
  obtain ⟨t,ht,he⟩ := inc s.val s.property
  have hv := (W.mem_relations S z).mp hz t ht
  dsimp only [z] at hv
  rw [← E.test] at hv
  simp only [reduced,W.cast_value R s.val t he] at hv
  exact hv

end Frame
end OddZeta.V3.Symplectic

#lint+ docBlameThm
