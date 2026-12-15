module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowCount
public import Mathlib.Data.Nat.Choose.Central

/-! # OddZeta.SingleRowLocal · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

/-- Expand the logarithm of a positive integer on any finite prime support. -/
theorem log_factorization {n : ℕ} (hn : 0 < n) {P : Finset ℕ} (hs : n.primeFactors ⊆ P) :
    log n = ∑ p ∈ P, (n.factorization p : ℝ) * log p := by
  calc
    log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * log p := by
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn.ne']
      rw [Nat.cast_prod, log_prod (fun p hp => Nat.cast_ne_zero.mpr
        (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero))]
      simp only [Nat.cast_pow, log_pow]
    _ = _ := by
      apply sum_subset hs
      intro p _ hp
      have h : n.factorization p = 0 := by
        by_contra hne
        exact hp (by simpa using Finsupp.mem_support_iff.mpr hne)
      rw [h, Nat.cast_zero, zero_mul]

/-- The absolute difference of two denominator orders, before weighting. -/
noncomputable def gap (q W p : ℕ) : ℝ :=
  |(q.factorization p : ℝ) - (W.factorization p : ℝ)|

/-- The local assumptions for one corrected denominator. On the retained primes
the expected orders are exact except on M, where an order can be lost. D is
twice the bound for the number of lost orders. The discarded set need not be
disjoint from M. -/
def LocalOrders (q W : ℕ) (M : Finset ℕ) (D Δ : ℝ) : Prop :=
  ∃ S : Finset ℕ,
    (∑ p ∈ S, gap q W p * log p) ≤ Δ / 2 ∧
    (∀ p : ℕ, p.Prime → p ∉ S → p ∉ M → q.factorization p = W.factorization p) ∧
    (∀ p ∈ M, p ∉ S → gap q W p ≤ D / 2)

/-- Local order data imply the global height comparison for this correction. -/
theorem LocalOrders.deviation {q W : ℕ} {M : Finset ℕ} {D Δ : ℝ}
    (h : LocalOrders q W M D Δ) (hq : 0 < q) (hW : 0 < W) (hD : 0 < D) :
    |log q - log W| ≤ Δ / 2 + D / 2 * mass M := by
  obtain ⟨S, hS, hgood, hbad⟩ := h
  let P := q.primeFactors ∪ W.primeFactors
  have hP : ∀ p ∈ P, Nat.Prime p := by
    intro p hp
    rcases mem_union.mp hp with h' | h' <;> exact Nat.prime_of_mem_primeFactors h'
  rw [log_factorization hq (show q.primeFactors ⊆ P from subset_union_left),
    log_factorization hW (show W.primeFactors ⊆ P from subset_union_right), ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let loss := fun p : ℕ => gap q W p * log p
  have h0 : ∀ p, 0 ≤ loss p := fun p => mul_nonneg (abs_nonneg _) (log_natCast_nonneg p)
  calc
    _ ≤ ∑ p ∈ P, ((if p ∈ S then loss p else 0) +
        (if p ∈ M then D / 2 * log p else 0)) := by
      refine sum_le_sum fun p hp => ?_
      rw [← sub_mul, abs_mul, abs_of_nonneg (log_natCast_nonneg p)]
      change loss p ≤ _
      by_cases hs : p ∈ S
      · rw [ite_eq_left hs]
        exact le_add_of_nonneg_right (by split <;> first | exact le_rfl |
          exact mul_nonneg (by positivity) (log_natCast_nonneg p))
      by_cases hm : p ∈ M
      · rw [ite_eq_right hs, zero_add, ite_eq_left hm]
        exact mul_le_mul_of_nonneg_right (hbad p hm hs) (log_natCast_nonneg p)
      · simp [loss, gap, hgood p (hP p hp) hs hm, hs, hm]
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, ← sum_filter, ← mul_sum]
      apply add_le_add
      · exact (sum_le_sum_of_subset_of_nonneg
          (show P.filter (· ∈ S) ⊆ S from fun _ hp => (mem_filter.mp hp).2)
          (fun p _ _ => h0 p)).trans hS
      · exact mul_le_mul_of_nonneg_left (mass_mono (fun _ hp => (mem_filter.mp hp).2))
          (by positivity)

/-- A threshold violation forces actual missing weight on that same row. -/
theorem LocalOrders.loss {q W : ℕ} {M : Finset ℕ} {D Δ : ℝ}
    (h : LocalOrders q W M D Δ) (hq : 0 < q) (hW : 0 < W) (hD : 0 < D)
    (hbad : Δ ≤ |log q - log W|) : Δ / D ≤ mass M := by
  rw [div_le_iff₀ hD]
  linarith only [hbad, h.deviation hq hW hD]

/-- The expected denominator on the grid of order s and parameter B. -/
def center (s B n : ℕ) : ℕ :=
  (∏ p ∈ (B*n).primesLE, p)^s * (B*n).choose n *
    ∏ p ∈ (Nat.gcd ((B*n).choose n) n.centralBinom).primeFactors, p

/-- A product over primes is positive on every finite support. -/
theorem prime_product_pos {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) :
    0 < ∏ p ∈ S, p := prod_pos fun p hp => (hs p hp).pos

/-- The logarithmic center has a positive integral representative. -/
theorem center_pos {B : ℕ} (hB : 1 ≤ B) (s n : ℕ) : 0 < center s B n := by
  exact mul_pos (mul_pos (pow_pos (prime_product_pos
    (fun _ hp => Nat.prime_of_mem_primesLE hp)) _)
    (Nat.choose_pos (Nat.le_mul_of_pos_left n hB)))
    (prime_product_pos (fun _ hp => Nat.prime_of_mem_primeFactors hp))

/-- Chebyshev's bound supplies the total weight at every dyadic scale. -/
theorem prime_budget (B X : ℕ) :
    mass (2 * B * X).primesLE ≤ (log 4 * 2 * B) * X := by
  rw [mass, ← Chebyshev.theta_eq_sum_primesLE_log]
  refine (Chebyshev.theta_le_log4_mul_x (by positivity)).trans_eq ?_
  push_cast
  ring

end OddZeta.SingleRow

#lint+ docBlameThm

