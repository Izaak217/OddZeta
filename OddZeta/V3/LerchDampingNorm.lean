module

import Batteries.Tactic.Lint
public import OddZeta.V3.LerchDampingMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Distinct prime ideals and their residue-degree budget · v3.0.0 -/

@[expose] public section

noncomputable section
namespace OddZeta.V3.Lerch.Damping

open Finset
open scoped Classical


/-- A finite collection of prime ideals. Separate indices over the same rational
prime have separate multiplicities but a shared residue-degree bound. -/
structure Ideals (d : ℕ) where
  /-- Ideal labels. -/
  I : Type
  /-- Only ideals meeting an orbit factor need be included. -/
  places : Finset I
  /-- Rational prime below each ideal. -/
  base : I → ℕ
  /-- Each such base actually is prime. -/
  prime : ∀ i ∈ places, (base i).Prime
  /-- Residue degree. -/
  degree : I → ℕ
  /-- Exponent of the prime ideal in the norm factorization. -/
  count : I → ℕ
  /-- Zero exponents are left out. -/
  positive : ∀ i ∈ places, 0 < count i
  /-- The residue degrees over one prime sum to at most the field degree. -/
  budget : ∀ p, (∑ i ∈ places with base i = p, degree i) ≤ d

namespace Ideals

variable {d e : ℕ} (D : Ideals d)

/-- The contribution of a single ideal to the absolute norm. -/
def weight (i : D.I) : ℕ := D.base i ^ (D.count i * D.degree i)

/-- The total norm contribution of the finite ideal list. -/
def mass : ℕ := ∏ i ∈ D.places, D.weight i

/-- The part supported at a particular residue order m. -/
def part (ord : D.I → ℕ) (m : ℕ) : ℕ :=
  ∏ i ∈ D.places with ord i = m, D.weight i

/-- Distinct maximal orders partition the primitive ideal list, even when two
ideals over one rational prime have different residue orders. -/
theorem mass_eq_prod (ord : D.I → ℕ) (S : Finset ℕ)
    (hS : ∀ i ∈ D.places, ord i ∈ S) : D.mass = ∏ m ∈ S, D.part ord m :=
  (prod_fiberwise_of_maps_to hS D.weight).symm

/-- The total contribution over p is bounded by the degree times the largest
allowed exponent at any one ideal, without multiplying that exponent by the
number of residue orders. -/
theorem fiber_dvd (p a : ℕ)
    (ha : ∀ i ∈ D.places, D.base i = p → D.count i ≤ a) :
    (∏ i ∈ D.places with D.base i = p, D.weight i) ∣ (p ^ a) ^ d := by
  let s := D.places.filter (fun i => D.base i = p)
  have he : (∏ i ∈ s, D.weight i) =
      p ^ (∑ i ∈ s, D.count i * D.degree i) := by
    rw [← prod_pow_eq_pow_sum]
    exact prod_congr rfl fun i hi => by rw [weight, (mem_filter.mp hi).2]
  rw [he, ← pow_mul]
  apply pow_dvd_pow
  refine le_trans ?_ (Nat.mul_le_mul_left a (D.budget p))
  rw [Finset.mul_sum]
  exact sum_le_sum fun i hi => Nat.mul_le_mul_right _
    (ha i (mem_filter.mp hi).1 (mem_filter.mp hi).2)

/-- The nonprimitive ideals with exponent at most one consume at most m₀ᵈ. -/
theorem simple_dvd (R : Finset ℕ) (hR : ∀ i ∈ D.places, D.base i ∈ R)
    (h1 : ∀ i ∈ D.places, D.count i ≤ 1) :
    D.mass ∣ (∏ p ∈ R, p) ^ d := by
  rw [D.mass_eq_prod D.base R hR, ← prod_pow]
  apply Finset.prod_dvd_prod_of_dvd
  intro p _
  simpa only [part, pow_one] using D.fiber_dvd p 1 (fun i hi _ => h1 i hi)

/-- The aggregate norm of primitive ideals divides eᵈ when the local Fourier
test has bounded each valuation by the rational exponent in e. -/
theorem mass_dvd (he : 0 < e)
    (hc : ∀ i ∈ D.places, D.count i ≤ e.factorization (D.base i)) :
    D.mass ∣ e ^ d := by
  have hm (i) (hi : i ∈ D.places) : D.base i ∈ e.factorization.support :=
    Finsupp.mem_support_iff.mpr ((D.positive i hi).trans_le (hc i hi)).ne'
  have hh : (∏ p ∈ e.factorization.support, p ^ e.factorization p) = e :=
    Nat.prod_factorization_pow_eq_self he.ne'
  rw [D.mass_eq_prod D.base _ hm]
  conv_rhs => rw [← hh, ← prod_pow]
  apply Finset.prod_dvd_prod_of_dvd
  intro p _
  exact D.fiber_dvd p _ (fun i hi h => by rw [← h]; exact hc i hi)

/-- This is (4) using just the common residue-degree budget, the lower mass per
maximal order, and the local valuation result. -/
theorem denominator {B : ℝ} {M : ℕ} (hd : 0 < d) (he : 0 < e) (hB : 1 ≤ B)
    (S : Finset ℕ) (hne : S.Nonempty) (hpos : ∀ m ∈ S, 0 < m)
    (hM : M ∣ S.lcm id) (ord : D.I → ℕ) (hS : ∀ i ∈ D.places, ord i ∈ S)
    (hl : ∀ m ∈ S, (B * m) ^ d ≤ (D.part ord m : ℝ))
    (hc : ∀ i ∈ D.places, D.count i ≤ e.factorization (D.base i)) :
    B * M ≤ (e : ℝ) := by
  apply maximal_mass hd he hB S hne hpos hM _ hl
  rw [← D.mass_eq_prod ord S hS]
  exact D.mass_dvd he hc

end Ideals

end OddZeta.V3.Lerch.Damping
end

#lint+ docBlameThm
