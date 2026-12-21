module

import Batteries.Tactic.Lint
public import OddZeta.V3.DepthMarking
public import Mathlib.NumberTheory.Padics.PadicVal.Basic



/-! # Odd reciprocal primes give a diagonal exterior minor · v3.0.0 -/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Binary


variable {K V W U : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
    {I O T : Type} {S : Set (Module.Dual K V)}

/-- Normalized rational valuations at a prime, used on the two endpoint units. -/
def leftVal (K : Type) [Field K] (p l : ℕ) : K :=
  (multiplicity l p : K) - (multiplicity l (p-1) : K)

/-- The class of the reciprocal has the negative valuation. -/
def rightVal (K : Type) [Field K] (p l : ℕ) : K := -(multiplicity l p : K)

private theorem primeZero {l p : ℕ} (hl : Nat.Prime l) (hp : Nat.Prime p) (h : l ≠ p) :
    multiplicity l p = 0 := by
  apply Nat.multiplicity_eq_zero_iff.mpr
  exact .inr (.inr (fun hdiv => ((Nat.dvd_prime hp).mp hdiv).elim hl.ne_one h))

/-- The test with valuations at two and at p detects exactly the p column. -/
theorem prime_minor {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (h : q ≠ 2) :
    leftVal K q 2 * rightVal K q p - leftVal K q p * rightVal K q 2 =
      if p = q then (multiplicity 2 (q-1) : K) else 0 := by
  have hh := primeZero Nat.prime_two hq (Ne.symm h)
  by_cases he : p = q
  · subst p
    simp [leftVal, rightVal, hh, Nat.multiplicity_self hq.one_lt]
  · simp [leftVal, rightVal, primeZero hp hq he, hh, he]

/-- A nonzero coefficient for each odd prime. -/
theorem prime_nonzero [CharZero K] {p : ℕ} (hp : Nat.Prime p) (h : p ≠ 2) :
    (multiplicity 2 (p-1) : K) ≠ 0 := by
  have ho := hp.eq_two_or_odd.resolve_left h
  have hl := hp.two_le
  have hd : 2 ∣ p-1 := by omega
  have hn : multiplicity 2 (p-1) ≠ 0 := by
    rw [Ne, Nat.multiplicity_eq_zero_iff]
    omega
  exact_mod_cast hn

/-- At odd primes the full exterior rank follows using only normalized
valuation functionals at two and at the selected primes. -/
theorem Paths.separated_primes [Fintype I] [CharZero K] (P : Paths K V W U I O T)
    (p : I → ℕ) (hp : ∀ i, Nat.Prime (p i)) (ho : ∀ i, p i ≠ 2)
    (hi : Function.Injective p) (val : ℕ → T)
    (a : ∀ i l, Nat.Prime l → P.a i (val l) = leftVal K (p i) l)
    (b : ∀ i l, Nat.Prime l → P.b i (val l) = rightVal K (p i) l) :
    P.Separated := by
  classical
  intro c h i
  have he := h (val 2,val (p i))
  rw [Finset.sum_eq_single i] at he
  · rw [wedge, a i _ Nat.prime_two, b i _ (hp i), a i _ (hp i), b i _ Nat.prime_two,
      prime_minor (hp i) (hp i) (ho i), ite_eq_left rfl] at he
    exact (mul_eq_zero.mp he).resolve_right (prime_nonzero (hp i) (ho i))
  · intro j _ hj
    have hh : p i ≠ p j := fun h' => hj (hi h'.symm)
    rw [wedge, a j _ Nat.prime_two, b j _ (hp i), a j _ (hp i), b j _ Nat.prime_two,
      prime_minor (hp i) (hp j) (ho j), ite_eq_right hh, mul_zero]
  · simp

end OddZeta.V3.Binary

#lint+ docBlameThm
