module

import Batteries.Tactic.Lint
public import OddZeta.V3.BetaMotionCounts
public import OddZeta.V3.BetaEulerFields

/-! # Recovery of the actual beta array and its relative rank · v3.0.0

The coefficient field contains the algebraic numbers and the
logarithms required by the exact reciprocity formula. The only
analytic restrictions on the marked arguments here are algebraicity
and membership of the open unit interval. Point independence enters
the lower bound separately through the marked orbit calculation.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta

variable {I L : Type} {q : I → ℕ} {J : I → Type} {t : ∀ i, J i → ℝ}
    {B : IntermediateField ℚ ℂ}

/-- The actual reciprocity theorem over every extension of the old
coefficient field inside the complex numbers. -/
theorem recovery (q : I → ℕ) (hB : algebraicClosure ℚ ℂ ≤ B)
    (hlog : ∀ z : ℂ, z ∈ algebraicClosure ℚ ℂ → z ≠ 0 → Complex.log z ∈ B)
    (ht : ∀ i j, t i j ∈ Set.Ioo (0:ℝ) 1)
    (ha : ∀ i j, (t i j : ℂ) ∈ algebraicClosure ℚ ℂ) : Recovery B q t := by
  intro F hf b hj
  let G := F.restrictScalars ℚ
  have hbg : B ≤ G := by
    intro z hz
    exact F.algebraMap_mem (⟨z,hz⟩ : B)
  rcases b with ⟨i,j,l,k⟩
  exact Euler.reciprocal_mem k (hB.trans hbg) (fun z h nz => hbg (hlog z h nz))
    (ht i j) (ht i l) (ha i j) (ha i l)
    (fun r => hf ⟨i,j,r⟩) (fun r => hf ⟨i,l,r⟩) hj

variable [∀ i, LinearOrder (J i)] [Fintype I] [∀ i, Fintype (J i)]

/-- Relative rank of the complete numerical list, including both
orientations, obtained from the lower bound on the retained rows. -/
theorem full_rank (hq : ∀ i, Odd (q i)) (hB : algebraicClosure ℚ ℂ ≤ B)
    (hlog : ∀ z : ℂ, z ∈ algebraicClosure ℚ ℂ → z ≠ 0 → Complex.log z ∈ B)
    (ht : ∀ i j, t i j ∈ Set.Ioo (0:ℝ) 1)
    (ha : ∀ i j, (t i j : ℂ) ∈ algebraicClosure ℚ ℂ)
    (hi : AlgebraicIndependent B (readValues q t)) :
    Algebra.trdeg B (generated B (arrayValues t (id : ArrayPole q J → ArrayPole q J))) =
      ↑(∑ i, (q i-1)/2 * ((Fintype.card (J i))^2 + 2 * Fintype.card (J i)) : ℕ) :=
  (recovery q hB hlog ht ha).full hq hi
end OddZeta.V3.Beta

#lint+ docBlameThm
