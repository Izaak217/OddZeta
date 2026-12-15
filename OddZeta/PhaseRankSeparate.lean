module

import Batteries.Tactic.Lint
public import OddZeta.PhaseRankRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.PhaseRankSeparate · v0.3.1

Separation of any one of five points by the product of two lines.
-/

@[expose] public section

noncomputable section
namespace OddZeta.Search.Phase

open Finset Matrix

namespace Conic

variable {n m : Fin 5 → ℤ}

/-- Coefficients of the product of two affine functions. -/
def productRow (a b c d e f : ℤ) : Fin 6 → ℤ :=
  ![a*d,a*e+b*d,a*f+c*d,b*e,b*f+c*e,c*f]

/-- The dot product with the evaluation row is multiplication of the two values. -/
theorem product_value (x y a b c d e f : ℤ) :
    evalRow x y ⬝ᵥ productRow a b c d e f =
      (a+b*x+c*y)*(d+e*x+f*y) := by
  simp [dotProduct,Fin.sum_univ_six,evalRow,productRow]
  ring

/-- Signed double area of a triangle of indexed points. -/
def area (n m : Fin 5 → ℤ) (i j k : Fin 5) : ℤ :=
  (n j-n i)*(m k-m i) - (n k-n i)*(m j-m i)

/-- The product of two secant equations as a quadratic coefficient vector. -/
def secants (n m : Fin 5 → ℤ) (a b c d : Fin 5) : Fin 6 → ℤ :=
  productRow (n a*m b-n b*m a) (m a-m b) (n b-n a)
    (n c*m d-n d*m c) (m c-m d) (n d-n c)

/-- Evaluating the secant product yields the product of two signed areas. -/
theorem secants_value (n m : Fin 5 → ℤ) (a b c d i : Fin 5) :
    evalRow (n i) (m i) ⬝ᵥ secants n m a b c d =
      area n m a b i * area n m c d i := by
  rw [secants,product_value]
  unfold area
  congr 1 <;> ring

/-- Pair the four indices other than the specified point. -/
theorem pairs (i : Fin 5) :
    ∃ a b c d : Fin 5, a ≠ b ∧ a ≠ i ∧ b ≠ i ∧ c ≠ d ∧ c ≠ i ∧ d ≠ i ∧
      ∀ t : Fin 5, t ≠ i → t = a ∨ t = b ∨ t = c ∨ t = d := by
  fin_cases i
  · exact ⟨1,2,3,4,by decide⟩
  · exact ⟨0,2,3,4,by decide⟩
  · exact ⟨0,1,3,4,by decide⟩
  · exact ⟨0,1,2,4,by decide⟩
  · exact ⟨0,1,2,3,by decide⟩

/-- The absence of collinear triples separates every evaluation row by
a vector with integer coefficients. -/
theorem separate (h : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
    (n j-n i)*(m k-m i) ≠ (n k-n i)*(m j-m i)) (i : Fin 5) :
    ∃ v : Fin 6 → ℤ, evalRow (n i) (m i) ⬝ᵥ v ≠ 0 ∧
      ∀ t, t ≠ i → evalRow (n t) (m t) ⬝ᵥ v = 0 := by
  obtain ⟨a,b,c,d,hab,hai,hbi,hcd,hci,hdi,ht⟩ := pairs i
  refine ⟨secants n m a b c d,?_,?_⟩
  · rw [secants_value]
    exact mul_ne_zero (sub_ne_zero.mpr (h a b i hab hai hbi))
      (sub_ne_zero.mpr (h c d i hcd hci hdi))
  · intro t hti
    rw [secants_value]
    rcases ht t hti with rfl|rfl|rfl|rfl <;> simp [area]

/-- The five rows are linearly independent over the integers. -/
theorem row_independent (h : ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k →
    (n j-n i)*(m k-m i) ≠ (n k-n i)*(m j-m i)) :
    LinearIndependent ℤ (fun i => evalRow (n i) (m i)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro b hb i
  obtain ⟨v,hv,ht⟩ := separate h i
  have he := congrArg (fun z => z ⬝ᵥ v) hb
  simp only [sum_dotProduct,smul_dotProduct,smul_eq_mul,zero_dotProduct] at he
  rw [sum_eq_single_of_mem i (mem_univ i) (fun t _ hti => by rw [ht t hti,mul_zero])] at he
  exact (mul_eq_zero.mp he).resolve_right hv

end Conic

end OddZeta.Search.Phase
end

#lint+ docBlameThm
