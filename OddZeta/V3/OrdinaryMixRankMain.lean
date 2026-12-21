module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixMain
public import OddZeta.V3.OrdinaryMixRankTest
public import OddZeta.V3.OrdinaryMixAlgebraic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixRankMain · v3.0.0

Applying the finite rational independence criterion to the simultaneous theorem.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Test

open MvPolynomial Asym.Ray

variable {ι σ K : Type} [Field K] [CharZero K] [Algebra K ℝ] [FiniteDimensional ℚ K]
    {l : ι → Coordinate} {x : σ → ℝ}

/-- A polynomial with coefficients in a real number field evaluates to
a curve period when its variables are curve periods. -/
theorem polynomial_period (hp : ∀ i, (x i:ℂ) ∈ curvePeriodField) (P : MvPolynomial σ K) :
    (aeval x P:ℂ) ∈ curvePeriodField := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C]
    have ha : IsAlgebraic ℚ a := IsAlgebraic.of_finite ℚ a
    exact algebraic_mem ha.algebraMap
  | add p q h₁ h₂ =>
    rw [map_add,Complex.ofReal_add]
    exact curvePeriodField.add_mem h₁ h₂
  | mul_X p i h =>
    rw [map_mul,aeval_X,Complex.ofReal_mul]
    exact curvePeriodField.mul_mem h (hp i)

/-- Rational functions of the admitted real periods supply the membership
input directly. -/
theorem periods_of_test (hp : ∀ i, (x i:ℂ) ∈ curvePeriodField)
    (P Q : ι → MvPolynomial σ K)
    (ho : ∀ i a, l i = .inr a → Q i ≠ 0 ∧ a = aeval x (P i) / aeval x (Q i)) :
    Periods l := by
  intro i a ha
  rw [(ho i a ha).2,Complex.ofReal_div]
  exact curvePeriodField.div_mem (polynomial_period hp _) (polynomial_period hp _)

/-- Approximation on the actual mixed coordinates from a rational rank
calculation on their common polynomial descriptions. -/
theorem by_rank [Fintype ι] [Nonempty ι] {G : Finset (Option ι × Option ι)} {δ ε : ℝ}
    (C : CoordinateSubspace) (hp : ∀ i, (x i:ℂ) ∈ curvePeriodField)
    (hx : AlgebraicIndependent K x)
    (z : Nat.Primes → MvPolynomial σ K) (P Q : ι → MvPolynomial σ K)
    (ho : ∀ i a, l i = .inr a → Q i ≠ 0 ∧ a = aeval x (P i) / aeval x (Q i))
    (hg : ∀ i p k, l i = .inl (p,k) →
      aeval x (z p) = Real.log p.val ∧
      ∀ q : (p.val-1).primeFactors, aeval x (z (primeVar q)) = Real.log q.val)
    (hr : (array (Module.finBasis ℚ K)
      (cleared (numerators l z P) (denominators l Q))).rank = Fintype.card ι + 1)
    (S : Finset Nat.Primes) (hG : ∀ a ∈ G, a.1 ≠ a.2)
    (hδ : 0 < δ) (hε : 0 < ε) :
    FreeProduct S (values l) ∧ RealInfima G S (values l) δ ε ∧
      Infima G S (values l) δ ε ∧ RealRows G S l δ ε ∧
      ∀ e, Encloses l e → ComputedRows G S l e δ ε :=
  OrdinaryMix.simultaneous C (periods_of_test hp P Q ho)
    ((mixed_iff l z hx P Q ho hg).mpr hr) S hG hδ hε

end Test

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
