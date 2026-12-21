module

import Batteries.Tactic.Lint
public import OddZeta.BettiRows
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Characters and the prime logarithms · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Character

open Finset

/-- Real logarithms of distinct primes, viewed in the period field. -/
def primeLog (p : Nat.Primes) : ℂ := Real.log p.val

/-- Evaluate a finite rational product of integral powers at a prime.
Unlike an analytic logarithm, this detects each exponent separately. -/
theorem prime_valuation (p : Nat.Primes) (s : Finset Nat.Primes) (z : Nat.Primes → ℤ) :
    padicValRat p.val (∏ q ∈ s, (q.val : ℚ) ^ z q) =
      ∑ q ∈ s, z q * padicValRat p.val (q.val : ℚ) := by
  classical
  have : Fact p.val.Prime := ⟨p.property⟩
  have hq (q : Nat.Primes) : (q.val : ℚ) ^ z q ≠ 0 :=
    zpow_ne_zero _ (Nat.cast_ne_zero.mpr q.property.ne_zero)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hn ih =>
    rw [prod_insert hn, sum_insert hn, padicValRat.mul (hq q) (prod_ne_zero_iff.mpr
      (fun r _ => hq r)), padicValRat.zpow, ih]

/-- Unique factorisation gives independence over the rationals. No result on
linear forms in logarithms with algebraic coefficients is needed. -/
theorem prime_independent : LinearIndependent ℚ primeLog := by
  classical
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  apply linearIndependent_iff'.mpr
  intro s z h p hp
  have hz : (∑ q ∈ s, (z q : ℝ) * Real.log q.val) = 0 := by
    apply Complex.ofReal_injective
    simpa only [primeLog, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
      Complex.ofReal_zero, zsmul_eq_mul] using h
  have hn (q : Nat.Primes) : 0 < (q.val : ℝ) ^ z q :=
    zpow_pos (Nat.cast_pos.mpr q.property.pos) _
  have he : (∏ q ∈ s, (q.val : ℚ) ^ z q) = 1 := by
    apply Rat.cast_injective (α := ℝ)
    simp only [Rat.cast_prod, Rat.cast_zpow, Rat.cast_natCast, Rat.cast_one]
    apply Real.log_injOn_pos (prod_pos (fun q _ => hn q)) zero_lt_one
    rw [Real.log_prod (fun q _ => (hn q).ne'), Real.log_one]
    simpa only [Real.log_zpow] using hz
  have hv := prime_valuation p s z
  rw [he, padicValRat.one, sum_eq_single_of_mem p hp, padicValRat.self p.property.one_lt,
    mul_one] at hv
  · exact hv.symm
  · intro q _ hqp
    have : Fact p.val.Prime := ⟨p.property⟩
    have : Fact q.val.Prime := ⟨q.property⟩
    rw [padicValRat.of_nat, multiplicity_primes (show p.val ≠ q.val from
      fun h => hqp (Subtype.ext h.symm)), Nat.cast_zero, mul_zero]

/-- Rational rows which evaluate to prime logarithms have full row rank even
after scalar extension. A rational functional detects any nonzero coefficient. -/
theorem prime_rows {P ι : Type} [Fintype P] [Fintype ι] (p : P → Nat.Primes)
    (hp : Function.Injective p) (q : P → ι → ℚ) (z : ι → ℂ)
    (hq : ∀ i, ∑ k, (q i k : ℂ) * z k = primeLog (p i)) :
    LinearIndependent AlgNumbers (fun i k => (q i k : AlgNumbers)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  by_contra hci
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℚ hci
  have hz (k : ι) : ∑ j, φ (c j) * q j k = 0 := by
    let ev : (ι → AlgNumbers) →ₗ[AlgNumbers] AlgNumbers := LinearMap.proj k
    have ht := congrArg ev hc
    simp only [map_sum, map_smul, map_zero] at ht
    change (∑ j, c j * (q j k : AlgNumbers)) = 0 at ht
    have hx (j : P) : c j * (q j k : AlgNumbers) = q j k • c j := by
      rw [mul_comm, Rat.smul_def]
    simp_rw [hx] at ht
    have hh := congrArg φ ht
    simpa only [map_sum, map_smul, smul_eq_mul, mul_comm, map_zero] using hh
  apply hφ
  apply Fintype.linearIndependent_iff.mp (prime_independent.comp p hp) (fun j => φ (c j)) _ i
  simp only [Function.comp_apply, ← hq, Rat.smul_def, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro k _
  simp_rw [← mul_assoc, ← Rat.cast_mul]
  rw [← sum_mul, ← Rat.cast_sum, hz k, Rat.cast_zero, zero_mul]

end OddZeta.V3.Character

#lint+ docBlameThm

