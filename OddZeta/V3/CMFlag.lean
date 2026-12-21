module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodCyclic

import Mathlib.Tactic.Ring

/-! # Twisting a triangular coefficient system · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.CM


open Finset
variable {Γ K I B : Type} [Group Γ] [Field K] [Fintype I] [Fintype B] [LinearOrder B]
    {r : Γ → B → K} {d : B → Γ → K} {χ : I → Γ → K}

/-- Right translations in a weight basis. The diagonal d is read
on the original row. No complete reducibility of that row is needed. -/
structure Flag (r : Γ → B → K) (d : B → Γ → K) where
  /-- Matrices in the ordered basis of the coefficient system. -/
  a : Γ → B → B → K
  /-- Convention for right translation. -/
  translate : ∀ g h j, r (g*h) j = ∑ k, r g k * a h k j
  /-- Weights change in only one direction. -/
  lower : ∀ g k j, j < k → a g k j = 0
  /-- Characters on the pure graded lines. -/
  diagonal : ∀ g k, a g k k = d k g

/-- The twisted value on a column. -/
def row (r : Γ → B → K) (χ : I → Γ → K) (g : Γ) (i : I × B) := χ i.1 g * r g i.2

variable (T : Flag r d)

/-- Applying a right translate minus a scalar to the equation for the row. -/
def difference (χ : I → Γ → K) (h : Γ) (z : K) (c : I × B → K) (i : I × B) : K :=
  χ i.1 h * (∑ j, T.a h i.2 j * c (i.1,j)) - z * c i

omit [Fintype I] in
/-- The leading term of a coefficient on an individual block. -/
theorem leading (h : Γ) (z : K) (c : I × B → K) (i : I) (b : B)
    (hc : ∀ j, b < j → c (i,j) = 0) :
    difference T χ h z c (i,b) = (χ i h * d b h - z) * c (i,b) := by
  have he : (∑ j, T.a h b j * c (i,j)) = d b h * c (i,b) := by
    rw [sum_eq_single b]
    · rw [T.diagonal]
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with h'|h'
      · rw [T.lower _ _ _ h',zero_mul]
      · rw [hc _ h',mul_zero]
    · simp
  simp only [difference,he,sub_mul,mul_assoc]

/-- The coefficient operator is adjoint to translation minus the scalar. -/
theorem evaluate (mult : ∀ i g h, χ i (g*h) = χ i g * χ i h)
    (g h : Γ) (z : K) (c : I × B → K) :
    (∑ i, difference T χ h z c i * row r χ g i) =
    (∑ i, c i * row r χ (g*h) i) - z * ∑ i, c i * row r χ g i := by
  simp only [difference,row,sub_mul,sum_sub_distrib,Finset.mul_sum,mul_assoc]
  congr 1
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [T.translate,mult,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  ring

end OddZeta.V3.CM

#lint+ docBlameThm
