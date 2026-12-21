module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchBoundaryRank
public import OddZeta.V3.LerchOrdinaryComplete
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The exact prime threshold in the ordinary half-shift logarithmic test · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch

open Finset Boundary
open scoped Classical


namespace Ordinary

variable {V P : Type} [AddCommGroup V] [Module ℂ V] {D : Places V P}

/-- Arithmetic data for ordinary quadratic factors. The inequality is the
nonarchimedean triangle inequality, applied before any linear extension. -/
structure Quadratic (D : Places V P) where
  /-- Change the sign of one designated prime square root. -/
  S : Nat.Primes → V →ₗ[ℂ] V
  /-- Rational primes remain fixed. -/
  prime : ∀ q p : Nat.Primes, S q (D.v (p.val : ℂ)) = D.v (p.val : ℂ)
  /-- The first factor is sent to its conjugate up to sign. -/
  minus : ∀ q : Nat.Primes,
    S q (D.v ((Real.sqrt q.val : ℂ) - 1)) = D.v ((Real.sqrt q.val : ℂ) + 1)
  /-- The second factor is sent to its conjugate up to sign. -/
  plus : ∀ q : Nat.Primes,
    S q (D.v ((Real.sqrt q.val : ℂ) + 1)) = D.v ((Real.sqrt q.val : ℂ) - 1)
  /-- Quadratic factors at other primes stay fixed. -/
  other : ∀ q p : Nat.Primes, p ≠ q → ∀ u : ℂ, u ^ 2 = 1 →
    S q (D.v ((Real.sqrt p.val : ℂ) - u)) = D.v ((Real.sqrt p.val : ℂ) - u)
  /-- The action transports valuations within their rational fibers. -/
  transport : ∀ q r, ∃ s, D.below s = D.below r ∧
    ∀ v, D.valuation r (S q v) = D.valuation s v
  /-- The normalized additive valuations obey the ultrametric inequality. -/
  triangle : ∀ r, ∀ x ∈ AlgNumbers, ∀ y ∈ AlgNumbers, x ≠ 0 → y ≠ 0 → x ≠ y →
    min (D.valuation r (D.v x)).re (D.valuation r (D.v y)).re ≤
      (D.valuation r (D.v (x - y))).re

namespace Quadratic

variable (A : Quadratic D)

include A in
/-- This action supplies the conjugation required for all untwisted high rows. -/
theorem conjugates (q : Nat.Primes) : Conjugates D q :=
  ⟨A.S q, A.prime q q, A.minus q, A.plus q⟩

/-- The half-shift difference has sign minus at its own prime. -/
theorem anti (q : Nat.Primes) : A.S q (difference D q) = -difference D q := by
  rw [difference, map_sub, A.minus, A.plus, neg_sub]

/-- The whole-shift sum has sign plus at its own prime. -/
theorem invariant (q : Nat.Primes) : A.S q (total D q) = total D q := by
  rw [total, map_add, A.minus, A.plus, add_comm]

/-- The difference at another prime has sign plus. -/
theorem fixed (q p : Nat.Primes) (h : p ≠ q) : A.S q (difference D p) = difference D p := by
  rw [difference, map_sub, A.other q p h 1 (one_pow 2), ← sub_neg_eq_add,
    A.other q p h (-1) (by norm_num)]

/-- Equal valuation fibers are stable under the independent sign changes. -/
theorem stable (q : Nat.Primes) (v : V) (h : D.diff v = 0) : D.diff (A.S q v) = 0 := by
  rw [D.diff_eq_zero_iff]
  intro r r' he
  obtain ⟨s, hs, ht⟩ := A.transport q r
  obtain ⟨s', hs', ht'⟩ := A.transport q r'
  rw [ht, ht']
  exact (D.diff_eq_zero_iff v).mp h _ _ (hs.trans (he.trans hs'.symm))

include A in
/-- The two conjugate factors differ by 2, so their smaller valuation is at most
the valuation of that rational integer. -/
theorem minimum (q : Nat.Primes) (r : P) :
    min (D.valuation r (D.v ((Real.sqrt q.val : ℂ) + 1))).re
      (D.valuation r (D.v ((Real.sqrt q.val : ℂ) - 1))).re ≤
      (D.valuation r (D.v (2 : ℂ))).re := by
  have hp : (1 : ℝ) < q.val := by exact_mod_cast q.property.one_lt
  have hr : 1 < Real.sqrt q.val := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hp
  have hs := inv_mem (radial_mem q.val 2)
  rw [radial_two, inv_inv] at hs
  have hn : (Real.sqrt q.val : ℂ) + 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hm : (Real.sqrt q.val : ℂ) - 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr hr).ne'
  have he : (Real.sqrt q.val : ℂ) + 1 - ((Real.sqrt q.val : ℂ) - 1) = 2 := by ring
  have h := A.triangle r _ (add_mem hs (one_mem _)) _ (sub_mem hs (one_mem _)) hn hm
    (sub_ne_zero.mp (by rw [he]; exact two_ne_zero))
  rwa [he] at h

include A in
/-- If the half-shift difference has constant valuations on every fiber, its
valuations all vanish by the sign change at q. -/
theorem vanishing (q : Nat.Primes) (h : D.diff (difference D q) = 0) (r : P) :
    D.valuation r (difference D q) = 0 := by
  obtain ⟨s, hs, ht⟩ := A.transport q r
  have he := ht (difference D q)
  rw [A.anti, map_neg, (D.diff_eq_zero_iff _).mp h s r hs] at he
  have hz := neg_eq_iff_add_eq_zero.mp he
  rw [← two_mul] at hz
  exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

include A in
/-- A vanishing half-shift test forces the divisibility p - 1 ∣ 4, including the
prime 2 with its full multiplicity. -/
theorem divides_four (q : Nat.Primes) (h : D.diff (difference D q) = 0) :
    q.val - 1 ∣ 4 := by
  have hp := q.property.two_le
  have hn : q.val - 1 ≠ 0 := by omega
  rw [← Nat.factorization_le_iff_dvd hn (by decide : 4 ≠ 0), Finsupp.le_def]
  intro p
  by_cases hpr : p.Prime
  · let l : Nat.Primes := ⟨p, hpr⟩
    have hv := A.vanishing q h (D.ref l)
    rw [difference, map_sub, sub_eq_zero] at hv
    have hb := A.minimum q (D.ref l)
    rw [hv, min_self] at hb
    have ht := congrArg (D.gauge l) (total_eq D q)
    rw [total, map_add, gauge_nat D l hn] at ht
    have he := congrArg Complex.re ht
    rw [Complex.add_re, Complex.natCast_re] at he
    change D.gauge l _ = D.gauge l _ at hv
    rw [hv] at he
    change (D.gauge l _).re ≤ (D.gauge l (D.v (2 : ℂ))).re at hb
    rw [← Nat.cast_ofNat (R := ℂ) (n := 2), gauge_nat D l (by decide : 2 ≠ 0),
      Complex.natCast_re] at hb
    rw [show 4 = 2 ^ 2 by decide, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    change (q.val - 1).factorization l.val ≤ 2 * Nat.factorization 2 l.val
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith
  · rw [Nat.factorization_eq_zero_of_not_prime _ hpr]
    exact Nat.zero_le _

include A in
/-- The ordinary half shift survives in the valuation-difference quotient at every
prime in the first row of table (1). -/
theorem nonzero (q : Nat.Primes) (hq : 7 ≤ q.val) : D.diff (difference D q) ≠ 0 := by
  intro h
  have := Nat.le_of_dvd (by decide : 0 < 4) (A.divides_four q h)
  omega

include A in
/-- Independent sign changes separate all surviving half-shift differences at
once, even when the rational prime supports of the factors overlap. -/
theorem independent {I : Type} [Fintype I] (p : I → Nat.Primes)
    (hp : Function.Injective p) (hm : ∀ i, 7 ≤ (p i).val) :
    LinearIndependent ℂ (fun i => D.diff (difference D (p i))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let v := ∑ j, c j • difference D (p j)
  have hv : D.diff v = 0 := by
    simp only [v, map_sum, map_smul]
    exact hc
  have hu : D.diff (v - A.S (p i) v) = 0 := by
    rw [map_sub, hv, A.stable _ _ hv, sub_zero]
  have he : v - A.S (p i) v = c i • ((2 : ℂ) • difference D (p i)) := by
    unfold v
    rw [map_sum, ← sum_sub_distrib, sum_eq_single i]
    · rw [map_smul, A.anti, smul_neg, sub_neg_eq_add, two_smul, smul_add]
    · intro j _ hj
      rw [map_smul, A.fixed _ _ (hp.ne hj), sub_self]
    · simp
  rw [he, map_smul, map_smul] at hu
  exact (smul_eq_zero.mp hu).resolve_right
    (smul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) (A.nonzero _ (hm i)))

end Quadratic

end Ordinary

end OddZeta.V3.Lerch
end

#lint+ docBlameThm
