module

import Batteries.Tactic.Lint
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Mathlib.Tactic.Ring

/-! # OddZeta.V3.BetaEndsUnramified · v3.0.0

A normalized discrete valuation over the last endpoint prime in the
cyclotomic coefficient field of the specified primitive factor.
-/

@[expose] public section

noncomputable section

namespace OddZeta.V3.Beta.Ends

variable {p q l d : ℕ} {A : Type*}


open IsDedekindDomain Ideal NumberField WithZero

/-- At a prime not dividing the level, a cyclotomic field has an
integer-valued valuation preserving the normalization of the rational prime.
This is used only for sign separation on a single primitive factor. -/
theorem unramified (K : Type*) [Field K] [NumberField K]
    [NeZero d] [IsCyclotomicExtension {d} ℚ K] (hp : p.Prime) (hd : ¬p ∣ d) :
    ∃ v : Valuation K ℤᵐ⁰, v p = exp (-1:ℤ) ∧
      ∀ n : ℕ, ¬p ∣ n → v n = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let I : Ideal ℤ := span {(p:ℤ)}
  have hn : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hi : I ≠ ⊥ := by simpa [I] using hn
  let : I.IsPrime := (span_singleton_prime hn).mpr (Nat.prime_iff_prime_int.mp hp)
  obtain ⟨P,hP,hL⟩ := (inferInstance : Nonempty (primesOver I (𝓞 K))).some
  let v : HeightOneSpectrum ℤ := ⟨I,inferInstance,hi⟩
  let w : HeightOneSpectrum (𝓞 K) := ⟨P,hP,ne_bot_of_liesOver_of_ne_bot hi P⟩
  let : w.asIdeal.LiesOver v.asIdeal := hL
  have hr : w.asIdeal.ramificationIdx ℤ = 1 :=
    IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p K P hd
  have he (n : ℕ) : w.valuation K n = v.intValuation (n:ℤ) := by
    have hs := HeightOneSpectrum.intValuation_liesOver v w (n:ℤ)
    rw [hr,pow_one] at hs
    rw [hs,← HeightOneSpectrum.valuation_of_algebraMap w (K := K)]
    simp
  refine ⟨w.valuation K,(he p).trans (v.intValuation_singleton hn rfl),?_⟩
  intro n h
  rw [he,HeightOneSpectrum.intValuation_eq_one_iff]
  change (n:ℤ) ∉ span {(p:ℤ)}
  rw [mem_span_singleton]
  exact_mod_cast h


end OddZeta.V3.Beta.Ends

#lint+ docBlameThm
