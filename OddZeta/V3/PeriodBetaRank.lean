module

import Batteries.Tactic.Lint
public import OddZeta.V3.PeriodBeta
public import OddZeta.V3.BetaMotionContribution
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure



/-! # Relative transcendence degree at odd levels · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Period


open Beta Finset
open scoped Classical
variable {I : Type} {q : I → ℕ} {J : I → Type} [∀ i, LinearOrder (J i)]
    [Fintype I] [∀ i, Fintype (J i)] {t : ∀ i, J i → ℝ}
    {B : IntermediateField ℚ ℂ}

/-- The analytic integral array, with both orientations of every
pair and all rotations. The independent subarray is deduced from
comparison and arithmetic data, rather than included as an input. -/
theorem beta_rank (hq : ∀ i, Odd (q i)) (hB : algebraicClosure ℚ ℂ ≤ B)
    (hlog : ∀ z : ℂ, z ∈ algebraicClosure ℚ ℂ → z ≠ 0 → Complex.log z ∈ B)
    (ht : ∀ i j, t i j ∈ Set.Ioo (0:ℝ) 1)
    (ha : ∀ i j, (t i j : ℂ) ∈ algebraicClosure ℚ ℂ)
    (data : ∀ N (c : Powers (Affine q J) N → B), Nonempty (BetaPacket q t N c)) :
    Algebra.trdeg B (generated B (arrayValues t (id : ArrayPole q J → ArrayPole q J))) =
      ↑(∑ i, (q i-1)/2 * ((Fintype.card (J i))^2 + 2 * Fintype.card (J i)) : ℕ) :=
  full_rank hq hB hlog ht ha (beta_independent data)

/-- Algebraic extensions of the old field, in particular extraction
of the roots needed to express rational Gamma values, cost no column. -/
theorem beta_algebraic (data : ∀ N (c : Powers (Affine q J) N → B),
    Nonempty (BetaPacket q t N c)) :
    AlgebraicIndependent (algebraicClosure B ℂ) (readValues q t) :=
  (beta_independent data).algebraicClosure

end OddZeta.V3.Period

#lint+ docBlameThm
