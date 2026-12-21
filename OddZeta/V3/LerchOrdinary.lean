module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchIndex
public import OddZeta.V3.LerchDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact ordinary selection and polynomial exception table · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open scoped Classical
open MvPolynomial

/-- Conductor one selects precisely the ordinary Lerch family. -/
abbrev Ordinary := {i : Index // i.f = 1}

/-- The retained entries in the ordinary table of Complete Lerch (1). -/
def Retained (i : Index) : Prop :=
  (i.a ≠ 1 / 2 ∧ i.a ≠ 1) ∨
  (i.a = 1 / 2 ∧ (7 ≤ i.p ∨ 2 ≤ i.k)) ∨
  (i.a = 1 ∧ ((2 < i.p ∧ 2 ≤ i.k) ∨ 4 ≤ i.k))

/-- Exactly the first three primes fall below the half-shift threshold. -/
theorem small_prime_iff (p : ℕ) (hp : p.Prime) :
    p < 7 ↔ p = 2 ∨ p = 3 ∨ p = 5 := by
  have h := hp.two_le
  have h4 : p ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hp)
  have h6 : p ≠ 6 := fun he => (by decide : ¬ Nat.Prime 6) (he ▸ hp)
  omega

/-- The complement of the selection rule is exactly the list of analytic exceptions. -/
theorem excluded_iff (i : Index) :
    ¬Retained i ↔ OrdinaryException i.p i.k i.a := by
  have hp := i.hp.two_le
  have hk := i.hk
  have hs := small_prime_iff _ i.hp
  have h1 : (i.a : ℝ) = 1 ↔ i.a = 1 := by norm_cast
  have h2 : (i.a : ℝ) = 1 / 2 ↔ i.a = 1 / 2 := by
    rw [← show ((1 / 2 : ℚ) : ℝ) = 1 / 2 by norm_num, Rat.cast_inj]
  rw [OrdinaryException, h1, h2, Retained]
  by_cases hh : i.a = 1 / 2
  · rw [hh]
    norm_num
    omega
  by_cases hw : i.a = 1
  · rw [hw]
    norm_num
    omega
  tauto

/-- Indices of the full comparison family. -/
abbrev Benchmark := Option (Nat.Primes ⊕ Character.Index)

/-- The polynomial replacing log n by its prime factorization. -/
def logPolynomial (n : ℕ) : MvPolynomial Benchmark AlgNumbers :=
  n.factorization.sum fun q e =>
    if h : q.Prime then (e : MvPolynomial Benchmark AlgNumbers) * X (some (.inl ⟨q, h⟩)) else 0

/-- Evaluation gives the actual logarithm, even at 1 where the sum is empty. -/
theorem aeval_logPolynomial (n : ℕ) :
    aeval Character.values (logPolynomial n) = (Real.log n : ℂ) := by
  rw [logPolynomial, Real.log_nat_eq_sum_factorization, Finsupp.sum, Finsupp.sum,
    map_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [dite_eq_left (Nat.prime_of_mem_primeFactors hq), map_mul, map_natCast, aeval_X,
    Complex.ofReal_mul, Complex.ofReal_natCast]
  rfl

/-- The explicit right sides of (2), as polynomials in the complete benchmark.
This polynomial is used only on excluded entries. -/
def exceptionPolynomial (p k : ℕ) (a : ℝ) : MvPolynomial Benchmark AlgNumbers :=
  if k = 1 then
    if a = 1 then (p : MvPolynomial Benchmark AlgNumbers) *
      (logPolynomial p - logPolynomial (p - 1))
    else if p = 2 then 4 * X (some (.inr signs_eight.index))
    else if p = 3 then 3 * X (some (.inr signs_twelve.index))
    else 5 * X (some (.inr signs_five.index))
  else if k = 2 then C ((6 : AlgNumbers)⁻¹) * X none ^ 2 - logPolynomial 2 ^ 2
  else C (7 / 4 : AlgNumbers) * X (some (.inr cubicIndex)) -
    C ((6 : AlgNumbers)⁻¹) * X none ^ 2 * logPolynomial 2 +
    C ((3 : AlgNumbers)⁻¹) * logPolynomial 2 ^ 3

/-- The full list of subtractions is unconditional, with all constants evaluated. -/
theorem aeval_exceptionPolynomial {p k : ℕ} {a : ℝ} (hp : 1 < p)
    (he : OrdinaryException p k a) :
    aeval Character.values (exceptionPolynomial p k a) =
      dirichlet (1 : DirichletCharacter ℂ 1) p k a := by
  have h2 : aeval Character.values (logPolynomial 2) = (Real.log 2 : ℂ) := by
    rw [aeval_logPolynomial, Nat.cast_ofNat]
  have hπ : Character.values none = (Real.pi : ℂ) := rfl
  have hz : Character.values (some (.inr cubicIndex)) = riemannZeta 3 := cubicIndex_value
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hs⟩ | ⟨rfl, rfl, rfl | rfl⟩
  · have hp' : (1 : ℝ) < p := by exact_mod_cast hp
    simp only [exceptionPolynomial, ite_true, map_mul, map_sub, map_natCast,
      aeval_logPolynomial, dirichlet_one_log hp,
      Real.log_div (zero_lt_one.trans hp').ne' (sub_pos.mpr hp').ne', Complex.ofReal_sub,
      Nat.cast_sub hp.le, Nat.cast_one]
  · rcases hs with rfl | rfl | rfl
    · rw [half_two_eq]
      norm_num [exceptionPolynomial, Character.values]
    · rw [half_three_eq]
      norm_num [exceptionPolynomial, Character.values]
    · rw [half_five_eq]
      norm_num [exceptionPolynomial, Character.values]
  · rw [dirichlet_two_two]
    rw [exceptionPolynomial, ite_eq_right (by decide), ite_eq_left rfl,
      map_sub, map_mul, map_pow, map_pow, aeval_C, map_inv₀, map_ofNat, aeval_X, hπ, h2]
    push_cast
    ring
  · rw [dirichlet_two_three]
    rw [exceptionPolynomial, ite_eq_right (by decide), ite_eq_right (by decide)]
    simp only [map_add, map_sub, map_mul, map_pow, aeval_C, map_inv₀, map_div₀,
      map_ofNat, aeval_X, hπ, h2, hz]
    ring

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
