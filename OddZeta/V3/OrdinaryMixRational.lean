module

import Batteries.Tactic.Lint
public import OddZeta.V3.OrdinaryMixRecipes
public import OddZeta.V3.OrdinaryMixRankMain
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! # OddZeta.V3.OrdinaryMixRational · v3.0.0

Finite rational rank and certified selector for rational functions of real periods.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.OrdinaryMix

open Filter Finset Curve Topology Asym Approx Witness

namespace Test

open MvPolynomial Asym.Ray OddZeta.V3.OrdinaryMix.Bracket

variable {ι σ K : Type} [Field K] [CharZero K] [Algebra K ℝ] [FiniteDimensional ℚ K]
    [Fintype ι] {l : ι → Coordinate} {x : σ → ℝ}
    {p q : ι → Formula σ K} {v : σ → Enclosure} {c : K → Enclosure}

/-- The finite rational matrix assembled from formal expressions, the
constant column, and the logarithms needed by each polynomial grid. -/
def matrix (l : ι → Coordinate) (z : Nat.Primes → MvPolynomial σ K)
    (p q : ι → Formula σ K) :=
  array (Module.finBasis ℚ K) (cleared
    (numerators l z (fun i => (p i).poly)) (denominators l (fun i => (q i).poly)))

/-- Independence over the rationals suffices for the independent real
arguments. Scalar extension to the coefficient number field is automatic. -/
theorem rank_iff (hx : AlgebraicIndependent ℚ x) (z : Nat.Primes → MvPolynomial σ K)
    (ho : Represents l x p q)
    (hg : ∀ i r k, l i = .inl (r,k) →
      aeval x (z r) = Real.log r.val ∧
      ∀ a : (r.val-1).primeFactors, aeval x (z (primeVar a)) = Real.log a.val) :
    InitialLI l ↔ (matrix l z p q).rank = Fintype.card ι + 1 :=
  mixed_iff l z (hx.extendScalars K) (fun i => (p i).poly) (fun i => (q i).poly) ho hg

/-- End-to-end rational-function version. It uses brackets only on the
arguments and actual coefficients. Every division in the finite search
is justified by the nonzero formal denominator and independence. -/
theorem certified [Nonempty ι] {G : Finset (Option ι × Option ι)} {δ ε : ℝ}
    (C : CoordinateSubspace) (hp : ∀ j, (x j:ℂ) ∈ curvePeriodField)
    (hx : AlgebraicIndependent ℚ x) (z : Nat.Primes → MvPolynomial σ K)
    (ho : Represents l x p q)
    (hg : ∀ i r k, l i = .inl (r,k) →
      aeval x (z r) = Real.log r.val ∧
      ∀ a : (r.val-1).primeFactors, aeval x (z (primeVar a)) = Real.log a.val)
    (hr : (matrix l z p q).rank = Fintype.card ι + 1)
    (hv : ∀ j, Brackets (x j) (v j)) (hc : Coefficients l c p q)
    (S : Finset Nat.Primes) (hG : ∀ a ∈ G, a.1 ≠ a.2)
    (hδ : 0 < δ) (hε : 0 < ε) :
    FreeProduct S (values l) ∧ RealInfima G S (values l) δ ε ∧
      Infima G S (values l) δ ε ∧ RealRows G S l δ ε ∧
      ComputedRows G S l (enclosures (streams l c v p q)
        (terminates (hx.extendScalars K) hv hc ho)) δ ε := by
  have hL := periods_of_test hp (fun i => (p i).poly) (fun i => (q i).poly) (l := l) ho
  have hi := (rank_iff hx z ho hg).mpr hr
  obtain ⟨ha,hb,hd,he,hf⟩ := OrdinaryMix.simultaneous C hL hi S hG hδ hε
  exact ⟨ha,hb,hd,he,hf _ (encloses (hx.extendScalars K) hv hc ho)⟩

end Test

end OddZeta.V3.OrdinaryMix
end

#lint+ docBlameThm
