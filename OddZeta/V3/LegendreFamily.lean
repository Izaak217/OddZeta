module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreInfiniteOrder
public import OddZeta.V3.LegendreKummer
public import OddZeta.V3.LegendreIndependence
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreFamily · v3.0.0

The full sparse family over any Galois extension containing the
square roots. For the congruence subfamily all point and displacement
independence statements are unconditional.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


variable {K : Type*} [Field K] [CharZero K] {a : ℕ → ℕ} {v : ℕ → K}

/-- A family of points over the chosen field with arbitrary signs. -/
def Sparse.points (H : Sparse p a) (hp : 1 < p)
    (hv : ∀ i, (v i)^2 = (radicand p (a i):K)) (i : ℕ) : Points K p :=
  point hp (H.prime i).one_lt (hv i)

variable [DecidableEq K]

/-- The displacement from Q of every point in this family. -/
def Sparse.paths (H : Sparse p a) (hp : 1 < p)
    (hv : ∀ i, (v i)^2 = (radicand p (a i):K)) (i : ℕ) : Points K p :=
  H.points hp hv i - marked K hp

/-- All members are nontorsion for the congruence subfamily. -/
theorem Sparse.infinite (H : Sparse p a) (hp : 1 < p) (ho : Odd p)
    (hc : ∀ i, a i ≡ 1 [MOD p-1])
    (hv : ∀ i, (v i)^2 = (radicand p (a i):K)) (i : ℕ) :
    ¬IsOfFinAddOrder (H.points hp hv i) :=
  point_infinite hp (H.prime i).one_lt ho
    ((H.prime i).odd_of_ne_two (by have := H.large i; omega)) (hc i) (hv i)

variable [IsGalois ℚ K]

/-- The triangular valuation table isolates one point on any finite list.
In this step no congruence restriction on the primes is imposed. -/
theorem Sparse.flip (H : Sparse p a) (hp : 1 < p)
    (hv : ∀ i, (v i)^2 = (radicand p (a i):K)) (s : Finset ℕ) (i : ℕ) (hi : i ∈ s) :
    ∃ σ : K ≃ₐ[ℚ] K, action p σ (H.points hp hv i) = - H.points hp hv i ∧
      ∀ j ∈ s, j ≠ i → action p σ (H.points hp hv j) = H.points hp hv j := by
  obtain ⟨σ,hσ⟩ := H.signs hp hv s (fun j => if j = i then -1 else 1)
    (fun j _ => by split <;> simp)
  refine ⟨σ,action_neg hp _ (hv i) ?_,?_⟩
  · simpa using hσ i hi
  intro j hj hne
  exact action_fixed hp _ (hv j) (by simpa [hne] using hσ j hj)

/-- For the full sparse family, nontorsion of each member is sufficient. -/
theorem Sparse.independent_of_infinite (H : Sparse p a) (hp : 1 < p)
    (hv : ∀ i, (v i)^2 = (radicand p (a i):K))
    (hn : ∀ i, ¬IsOfFinAddOrder (H.points hp hv i)) :
    IndependentModTorsion (H.points hp hv) := by
  apply independent_of_actions hn
  intro s i hi
  obtain ⟨σ,hσ⟩ := H.flip hp hv s i hi
  exact ⟨action p σ,hσ⟩

/-- No external input about points is needed for the congruence subfamily. -/
theorem Sparse.independent (H : Sparse p a) (hp : 1 < p) (ho : Odd p)
    (hc : ∀ i, a i ≡ 1 [MOD p-1])
    (hv : ∀ i, (v i)^2 = (radicand p (a i):K)) :
    IndependentModTorsion (H.points hp hv) :=
  H.independent_of_infinite hp hv (H.infinite hp ho hc hv)

/-- The relevant elliptic logarithms start at Q. Their actual endpoint
differences are independent modulo torsion as well. -/
theorem Sparse.paths_independent (H : Sparse p a) (hp : 1 < p) (ho : Odd p)
    (hc : ∀ i, a i ≡ 1 [MOD p-1])
    (hv : ∀ i, (v i)^2 = (radicand p (a i):K)) :
    IndependentModTorsion (H.paths hp hv) :=
  (H.independent hp ho hc hv).sub_two (marked_two K hp)


end OddZeta.V3.Legendre

#lint+ docBlameThm
