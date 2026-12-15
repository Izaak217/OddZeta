module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import OddZeta.SingleRowMissing
public import OddZeta.SingleRowNumerator
public import OddZeta.SingleRow

/-! # OddZeta.SingleRowOverlap · v0.3.1 -/

@[expose] public section

namespace OddZeta.SingleRow
open Finset Real

/-- Distinct prime divisors of a positive integer have bounded total weight. -/
theorem mass_divisors {S : Finset ℕ} {w : ℕ} (hw : 0 < w)
    (hp : ∀ p ∈ S, Nat.Prime p) (hd : ∀ p ∈ S, p ∣ w) : mass S ≤ log w := by
  have hh := prod_primes_dvd w (fun p h => (hp p h).prime) hd
  have hx := log_le_log (Nat.cast_pos.mpr (prime_product_pos hp))
    (Nat.cast_le.mpr (Nat.le_of_dvd hw hh))
  rw [Nat.cast_prod, log_prod (fun p h => Nat.cast_ne_zero.mpr (hp p h).ne_zero)] at hx
  exact hx

/-- Explicit coefficient of the pairwise loss estimate. -/
noncomputable def overlapConstant (A : ℕ) (C : ℝ) : ℝ :=
  (log 2 + 40 * cost (envelope A C)) + heightConstant A C

/-- The pair coefficient is positive even for zero delay. -/
theorem overlap_pos (A : ℕ) {C : ℝ} (hC : 0 ≤ C) : 0 < overlapConstant A C := by
  have he : 1 ≤ envelope A C := by unfold envelope; linarith [show 0 ≤ (A:ℝ) by positivity]
  have he' := zero_lt_one.trans_le he
  have hd := log_nonneg he
  have h2 := log_pos (show (1:ℝ) < 2 by norm_num)
  have h4 := log_pos (show (1:ℝ) < 4 by norm_num)
  have ht := log_pos (show (1:ℝ) < 13 by norm_num)
  unfold overlapConstant heightConstant cost
  positivity

/-- True two-row missing-prime loss on an arbitrary retained set.
All that is needed from each prime is its two separate single-row tests. -/
theorem intersection_bound {A n h e k : ℕ} {X C : ℝ} (hA : 0 < A) (hn : 2 ≤ n)
    (hX : 1 ≤ log X) (hC : 0 ≤ C) (hnX : (n : ℝ) ≤ 2*X)
    (hh : 1 ≤ (h : ℝ)) (hhX : (h : ℝ) ≤ X) (he : (e : ℝ) ≤ C * log X)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Missing p k A e n ∧ Missing p k A e (n+h)) :
    mass S ≤ overlapConstant A C * budget X h := by
  obtain ⟨w,hw,heq,hu⟩ := short_witness hA hn hX hC hnX hh hhX he
  have hn' : 0 < n := by omega
  have hd := clearing_pos hA hn' h e
  have ht := mass_divisors (mul_pos hd hw) (S := S) (fun p hp => (hS p hp).1.prime)
    (fun p hp => missing_dvd hA hn' (hS p hp).1 (hS p hp).2 heq)
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at ht
  rw [overlapConstant, add_mul]
  exact ht.trans (add_le_add (dyadic_clearing hA hn' hX hC hnX hh hhX he) hu)

/-- The pair hypothesis of the tail theorem follows from local tests alone. -/
theorem dyadic_overlap {A X e k : ℕ} {C : ℝ} (hA : 0 < A) (hx : 2 ≤ X)
    (hX : 1 ≤ log X) (hC : 0 ≤ C) (he : (e : ℝ) ≤ C * log X)
    (M : ℕ → Finset ℕ) (hM : ∀ n ∈ Ico X (2*X), ∀ p ∈ M n, Missing p k A e n)
    (n : ℕ) (hn : n ∈ Ico X (2*X)) (m : ℕ) (hm : m ∈ Ico X (2*X)) (hlt : n < m) :
    mass (M n ∩ M m) ≤ overlapConstant A C * (entropy X ((m:ℝ)-n) + log X^2) := by
  obtain ⟨hlo,hhi⟩ := mem_Ico.mp hn
  have hmu := (mem_Ico.mp hm).2
  have hd : (m:ℝ)-n = ((m-n:ℕ):ℝ) := (Nat.cast_sub hlt.le).symm
  rw [hd]
  refine intersection_bound (k:=k) hA (hx.trans hlo) hX hC (by exact_mod_cast hhi.le)
    (by exact_mod_cast (by omega : 1 ≤ m-n)) (by exact_mod_cast (by omega : m-n ≤ X)) he _ ?_
  intro p hp
  obtain ⟨h1,h2⟩ := mem_inter.mp hp
  rw [Nat.add_sub_of_le hlt.le]
  exact ⟨hM n hn p h1,hM m hm p h2⟩

/-- A binary-height tail on actual rows, requiring only single-row local
information. In particular this theorem takes no pairwise estimates. -/
theorem binary_rows {A X e k : ℕ} {C D : ℝ} (M : ℕ → Finset ℕ) (q : ℕ → ℕ)
    (hA : 0 < A) (hx : 2 ≤ X) (hX : 1 ≤ log X) (hC : 0 ≤ C) (hD : 0 < D)
    (he : (e:ℝ) ≤ C * log X)
    (hsize : (16:ℝ)^3 * (4:ℕ).factorial ≤ log X)
    (hlarge : (4 * (log 4 * 2 * (A+1:ℕ)) * overlapConstant A C * D^2)^3 *
      (7:ℕ).factorial ≤ log X)
    (hM : ∀ n ∈ Ico X (2*X), ∀ p ∈ M n, Missing p k A e n)
    (hP : ∀ n ∈ Ico X (2*X), M n ⊆ (2*(A+1)*X).primesLE)
    (ho : ∀ n ∈ Ico X (2*X), 0 < q n ∧
      LocalOrders (q n) (center (k+3) (A+1) n) (M n) D ((X / Nat.clog 2 X : ℕ) * log 2)) :
    let b := X / Nat.clog 2 X
    let W := center (k+3) (A+1)
    let U : ℝ := log 4 * 2 * (A+1 : ℕ)
    (((Ico X (2*X)).filter (fun n => ¬ (W n ≤ 2^b * q n ∧ q n ≤ 2^b * W n))).card : ℝ)
      ≤ (4 * U * D * shrink U (overlapConstant A C) D * 16^4) * (log X)^4 := by
  have h4 := log_pos (show (1:ℝ) < 4 by norm_num)
  exact binary_tail _ M q _ hx (by positivity) (overlap_pos A hC) hD hsize hlarge
    (prime_budget (A+1) X) hP
    (fun n hn => ⟨(ho n hn).1,center_pos (by omega) _ _,(ho n hn).2⟩)
    (dyadic_overlap hA hx hX hC he M hM)

end OddZeta.SingleRow

#lint+ docBlameThm

