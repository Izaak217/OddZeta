module

import Batteries.Tactic.Lint
public import OddZeta.V3.LegendreValuation
public import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.LegendreSequence · v3.0.0

A sparse infinite sequence of primes and independence of the corresponding
square classes. The congruence needed for the later 2-adic argument is
imposed only on the constructed sequence.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Legendre

variable {p q l : ℕ}


open Finset

/-- Any increasing prime sequence with enough space for the previous factors. -/
structure Sparse (p : ℕ) (a : ℕ → ℕ) : Prop where
  /-- Each index is prime. -/
  prime : ∀ i, (a i).Prime
  /-- The primes exceed three. -/
  large : ∀ i, 3 < a i
  /-- The primes exceed the Legendre parameter denominator. -/
  above : ∀ i, p < a i
  /-- Consecutive primes grow by a factor larger than p. -/
  step : ∀ i, p * a i < a (i+1)

/-- Arbitrarily large candidates congruent to 1 modulo p−1 give the
infinite sequence used for the elementary doubling argument. -/
theorem sparse_exists (hp : 1 < p) :
    ∃ a, Sparse p a ∧ ∀ i, a i ≡ 1 [MOD p-1] := by
  choose f hprime hlarge hmod using
    fun n : ℕ => Nat.exists_prime_gt_modEq_one (max (max p 3) (p*n))
      (show p-1 ≠ 0 by omega)
  let a : ℕ → ℕ := Nat.rec (f 1) (fun _ z => f z)
  have hea : ∀ i, ∃ n, a i = f n := by
    rintro (_|i)
    · exact ⟨1,rfl⟩
    exact ⟨a i,rfl⟩
  refine ⟨a,⟨?_,?_,?_,?_⟩,?_⟩
  · intro i
    obtain ⟨n, hn⟩ := hea i
    rw [hn]
    exact hprime n
  · intro i
    obtain ⟨n, hn⟩ := hea i
    rw [hn]
    have := hlarge n
    omega
  · intro i
    obtain ⟨n, hn⟩ := hea i
    rw [hn]
    have := hlarge n
    omega
  · intro i
    change p * a i < f (a i)
    exact lt_of_le_of_lt (le_max_right ..) (hlarge _)
  intro i
  obtain ⟨n, hn⟩ := hea i
  rw [hn]
  exact hmod n

variable {a : ℕ → ℕ}

/-- The indexing by natural numbers is strictly increasing. -/
theorem Sparse.strictMono (H : Sparse p a) (hp : 1 < p) : StrictMono a :=
  strictMono_nat_of_lt_succ fun i =>
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) (H.step i)

/-- Every new prime avoids all the earlier factors. -/
theorem Sparse.spacing (H : Sparse p a) (hp : 1 < p) {i j : ℕ} (h : i < j) :
    p * a i < a j :=
  lt_of_lt_of_le (H.step i) ((H.strictMono hp).monotone h)

/-- The valuation of a product of nonzero rationals. -/
theorem val_prod [Fact q.Prime] (s : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ i, f i ≠ 0) :
    padicValRat q (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat q (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,padicValRat.mul (hf _) (prod_ne_zero_iff.mpr
      (fun j _ => hf j)),ih]

/-- Every nonempty finite product has valuation −3 at the largest index prime. -/
theorem Sparse.val_product (H : Sparse p a) (hp : 1 < p)
    {s : Finset ℕ} (hs : s.Nonempty) :
    padicValRat (a (s.max' hs)) (∏ i ∈ s, radicand p (a i)) = -3 := by
  let : Fact (a (s.max' hs)).Prime := ⟨H.prime _⟩
  have ha (i : ℕ) := (H.prime i).one_lt
  rw [val_prod _ _ (fun i => (radicand_pos hp (ha i)).ne')]
  rw [sum_eq_single_of_mem (s.max' hs) (s.max'_mem hs)]
  · exact val_fresh hp (H.prime _) (H.above _)
  intro i hi hne
  exact val_earlier hp (ha i) (H.prime _) (H.spacing hp
    (lt_of_le_of_ne (s.le_max' _ hi) hne))

/-- The radicands are independent modulo squares of rational numbers. -/
theorem Sparse.not_square (H : Sparse p a) (hp : 1 < p)
    {s : Finset ℕ} (hs : s.Nonempty) : ¬IsSquare (∏ i ∈ s, radicand p (a i)) := by
  let : Fact (a (s.max' hs)).Prime := ⟨H.prime _⟩
  rintro ⟨x,hx⟩
  have hv := H.val_product hp hs
  rw [hx,← sq,padicValRat.pow] at hv
  norm_num at hv
  omega


end OddZeta.V3.Legendre

#lint+ docBlameThm
