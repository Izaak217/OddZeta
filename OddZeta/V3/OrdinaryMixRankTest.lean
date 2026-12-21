module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixRank
public import OddZeta.V3.OrdinaryMixGridPolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixRankTest · v3.0.0

Prime-logarithm substitutions and the rational rank criterion on mixed lists.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Test

open MvPolynomial Asym.Ray

variable {ι σ K : Type} [Field K] [CharZero K]
    (l : ι → Coordinate) (z : Nat.Primes → MvPolynomial σ K)

/-- The constant one is the first column. Polynomial grids use their
actual expansion in the needed prime logarithms. -/
def numerators (P : ι → MvPolynomial σ K) : Option ι → MvPolynomial σ K
  | none => 1
  | some i => match l i with
    | .inl (p,k) => gridPoly z p k
    | .inr _ => P i

/-- Only the ordinary coordinates need individual denominators. -/
def denominators (Q : ι → MvPolynomial σ K) : Option ι → MvPolynomial σ K
  | none => 1
  | some i => match l i with
    | .inl _ => 1
    | .inr _ => Q i

variable [Algebra K ℝ] [FiniteDimensional ℚ K] [Fintype ι] {x : σ → ℝ}

/-- Full numerical independence of the constant and the initial slopes
is equivalent to one finite rational matrix rank equality. -/
theorem mixed_iff (hx : AlgebraicIndependent K x)
    (P Q : ι → MvPolynomial σ K)
    (ho : ∀ i a, l i = .inr a → Q i ≠ 0 ∧ a = aeval x (P i) / aeval x (Q i))
    (hg : ∀ i p k, l i = .inl (p,k) →
      aeval x (z p) = Real.log p.val ∧
      ∀ q : (p.val-1).primeFactors, aeval x (z (primeVar q)) = Real.log q.val) :
    InitialLI l ↔
      (array (Module.finBasis ℚ K)
        (cleared (numerators l z P) (denominators l Q))).rank = Fintype.card ι + 1 := by
  apply initial_iff l hx
  · rintro (_|i)
    · exact one_ne_zero
    rw [denominators]
    rcases he : l i with ⟨p,k⟩|a
    · exact one_ne_zero
    · exact (ho i a he).1
  · rintro (_|i)
    · simp [numerators,denominators]
    rw [Option.elim_some,numerators,denominators]
    rcases he : l i with ⟨p,k⟩|a
    · obtain ⟨hp,hq⟩ := hg i p k he
      simpa only [map_one,div_one] using (gridPoly_eval z p k hp hq).symm
    · exact (ho i a he).2

end Test

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
